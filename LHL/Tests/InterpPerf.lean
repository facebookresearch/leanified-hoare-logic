-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  Performance of the fast interpreter (`LHL.Interp.frun`, `Program.exec`).

  Benchmarks (`main` below; building this file only runs the small
  `#guard` versions):

  * `store`: 100,000 stores into a 65,536-cell global array (64 KB of C
    bytes), `buf[i % 65536] := i`, in a `while` loop of `main`;
  * `call`: the same stores through a procedure `put(j, v)`;
  * `crc`: fill the 65,536-cell array (65,536 stores), then CRC-32
    (bitwise, reflected polynomial 0xEDB88320) over it with 32-bit
    bit-vector operations: 524,288 inner iterations of
    `mask := -(crc & 1); crc := (crc >> 1) ^ (0xEDB88320 & mask)`; the result
    is checked against a native `UInt32` implementation;
  * `ref N`: the reference interpreter `run` on `store` with N stores, for
    contrast (Core's state is functions and lists: every store copies a
    list prefix and every update adds a closure layer, so time is
    quadratic).

  Run (from the repository root, after `lake build LHL.Interp`):

    lake env lean --run LHL/Tests/InterpPerf.lean [store|call|crc|ref N]

  This interprets the IR of the LHL modules.  For compiled code, build the
  module libraries (`lake build LHL.Interp:dynlib`) and load them:

    L=.lake/build/lib/lean
    lake env lean --load-dynlib=$L/LHL_LHL_Core.so \
      --load-dynlib=$L/LHL_LHL_Interp_Ref.so --load-dynlib=$L/LHL_LHL_Interp_Fast.so \
      --load-dynlib=$L/LHL_LHL_Interp_Program.so --run LHL/Tests/InterpPerf.lean crc

  Measurements (2026-11-27, Lean 4.35.0, x86-64 Linux, `/usr/bin/time -v`;
  "baseline" is the same command doing no work, i.e. the `lean` process
  with the LHL environment loaded, which dominates the RSS):

  | benchmark                          | IR interpreted | compiled (dynlib) | max RSS (IR / compiled) |
  |------------------------------------|---------------:|------------------:|------------------------:|
  | baseline                           |           0 ms |              0 ms |       627 MB / 629 MB   |
  | store, 100k stores                 |        1133 ms |             42 ms |       631 MB / 630 MB   |
  | call, 100k calls + stores          |        2097 ms |             72 ms |       627 MB / 631 MB   |
  | crc, 65,536 stores + 524,288 iters |       12146 ms |           2108 ms |       629 MB / 633 MB   |
  | store, 1M stores                   |       10972 ms |            273 ms |       629 MB / 629 MB   |

  Memory is flat: the RSS does not grow with the number of stores (1M
  stores into the 65,536-cell array leave it at the baseline), so arrays
  are updated in place, including inside callees.  Time is linear in the
  number of executed commands (store: 1.1 s for 100k, 11 s for 1M
  interpreted; 42 ms / 273 ms compiled).  The CRC loop is dominated by
  Core's `BitVec`-based operators (`BvBinOp.apply`), about 1.2 µs per inner
  iteration compiled.

  For contrast, the reference interpreter `run` on `store` (compiled):
  1k stores 105 ms / 644 MB, 2k 216 ms / 682 MB, 4k 482 ms / 819 MB, 8k
  1137 ms / 1385 MB: memory grows quadratically (each store keeps a copied
  list prefix alive behind the `upd` closures), which is what the fast
  interpreter removes.
-/
import LHL.Interp

namespace LHL.Tests.InterpPerf

open LHL LHL.Interp

def L (s : String) : Expr := .lvar ⟨s⟩
def G (s : String) : Expr := .gvar ⟨s⟩
instance : OfNat Expr k := ⟨.lit k⟩
def set (x : String) (e : Expr) : Cmd := .lassign ⟨x⟩ e
def seqs : List Cmd → Cmd
  | [] => .skip
  | [c] => c
  | c :: cs => .seq c (seqs cs)
def bv32 (op : BvBinOp) (a b : Expr) : Expr := .bvBinop 32 op a b
def incr (x : String) : Cmd := set x (.intBinop .add (L x) 1)
def lt (a b : Expr) : BExpr := .intCmp .lt a b

def bufSize : Int := 65536

/-- A program with one global array `buf` of `size` cells and procedures
    `main` and `put`. -/
def mkProg (size : Int) (main : Cmd) : Program where
  ints := []
  arrays := [(⟨"buf"⟩, .lit size)]
  procs := [(⟨"main"⟩, { params := [], locals := [⟨"i"⟩, ⟨"j"⟩, ⟨"crc"⟩, ⟨"mask"⟩], body := main }),
            (⟨"put"⟩, { params := [⟨"j"⟩, ⟨"v"⟩], locals := [], body := .store ⟨"buf"⟩ (L "j") (L "v") })]
  main := ⟨"main"⟩

/-- `for i < n: buf[i % size] := i`. -/
def storeLoop (size n : Int) : Cmd :=
  seqs [set "i" 0,
    .whileDo (lt (L "i") (.lit n))
      (seqs [.store ⟨"buf"⟩ (.intBinop .mod (L "i") (.lit size)) (L "i"), incr "i"])]

/-- The same stores through `put`. -/
def callLoop (size n : Int) : Cmd :=
  seqs [set "i" 0,
    .whileDo (lt (L "i") (.lit n))
      (seqs [.call ⟨"put"⟩ [.intBinop .mod (L "i") (.lit size), L "i"], incr "i"])]

/-- Fill `buf[i] := (7 i + 3) mod 256`, then CRC-32 of the `n` bytes,
    returned by `retv`. -/
def crcMain (n : Int) : Cmd :=
  seqs [
    set "i" 0,
    .whileDo (lt (L "i") (.lit n))
      (seqs [.store ⟨"buf"⟩ (L "i") (.intBinop .mod (.intBinop .add (.intBinop .mul 7 (L "i")) 3) 256),
             incr "i"]),
    set "crc" (.bvLit 32 0xFFFFFFFF),
    set "i" 0,
    .whileDo (lt (L "i") (.lit n))
      (seqs [
        set "crc" (bv32 .xor (L "crc") (bv32 .and (.aread ⟨"buf"⟩ (L "i")) (.bvLit 32 0xFF))),
        set "j" 0,
        .whileDo (lt (L "j") 8)
          (seqs [set "mask" (.bvUnop 32 .neg (bv32 .and (L "crc") (.bvLit 32 1))),
                 set "crc" (bv32 .xor (bv32 .lshr (L "crc") 1) (bv32 .and (.bvLit 32 0xEDB88320) (L "mask"))),
                 incr "j"]),
        incr "i"]),
    .retv (.bvUnop 32 .not (L "crc"))]

/-- Native CRC-32 of the same bytes. -/
def crcNative (n : Nat) : UInt32 := Id.run do
  let mut crc : UInt32 := 0xFFFFFFFF
  for i in [0:n] do
    crc := crc ^^^ ((7 * i + 3) % 256).toUInt32
    for _ in [0:8] do
      let mask : UInt32 := 0 - (crc &&& 1)
      crc := (crc >>> 1) ^^^ (0xEDB88320 &&& mask)
  return ~~~crc

def fuel : Nat := 1000000000

def bufSum (r : MRes) : Option Int :=
  match r with
  | .done (.ok e, _) => some ((e.state.arr ⟨"buf"⟩).foldl (· + ·) 0)
  | _ => none

def retVal (r : MRes) : Option Int :=
  match r with
  | .done (.ok (.ret (some v) _), _) => some v
  | _ => none

/-- Expected sum of `buf` after `n` stores `buf[i % size] := i` (from zeros). -/
def expectedSum (size n : Nat) : Int := Id.run do
  let mut a := Array.replicate size (0 : Int)
  for i in [0:n] do
    a := a.set! (i % size) i
  return a.foldl (· + ·) 0

-- Small versions, checked when the file is built.
#guard bufSum ((mkProg 64 (storeLoop 64 1000)).exec fuel [] []) = some (expectedSum 64 1000)
#guard bufSum ((mkProg 64 (callLoop 64 1000)).exec fuel [] []) = some (expectedSum 64 1000)
#guard retVal ((mkProg 300 (crcMain 300)).exec fuel [] []) = some (crcNative 300).toNat
-- CRC-32 of the ASCII bytes "123456789" is 0xCBF43926 (the standard check value)
#guard retVal ((mkProg 9 (seqs [
    set "i" 0,
    .whileDo (lt (L "i") 9) (seqs [.store ⟨"buf"⟩ (L "i") (.intBinop .add (L "i") 49), incr "i"]),
    set "crc" (.bvLit 32 0xFFFFFFFF), set "i" 0,
    .whileDo (lt (L "i") 9)
      (seqs [set "crc" (bv32 .xor (L "crc") (.aread ⟨"buf"⟩ (L "i"))), set "j" 0,
        .whileDo (lt (L "j") 8)
          (seqs [set "mask" (.bvUnop 32 .neg (bv32 .and (L "crc") (.bvLit 32 1))),
                 set "crc" (bv32 .xor (bv32 .lshr (L "crc") 1) (bv32 .and (.bvLit 32 0xEDB88320) (L "mask"))),
                 incr "j"]),
        incr "i"]),
    .retv (.bvUnop 32 .not (L "crc"))])).exec fuel [] []) = some 0xCBF43926

/-- The reference interpreter on `store`, from the matching Core state. -/
def refStore (n : Int) : Option Int :=
  let prog := mkProg bufSize (storeLoop bufSize n)
  let σ : State := (entryState prog [] []).toState
  match run fuel prog.table (storeLoop bufSize n) σ [] with
  | .done (.ok e, _) => some ((e.state.glob.arrs ⟨"buf"⟩).foldl (· + ·) 0)
  | _ => none

end LHL.Tests.InterpPerf

open LHL.Tests.InterpPerf in
def main (args : List String) : IO Unit := do
  let t0 ← IO.monoMsNow
  match args with
  | ["store"] => IO.println s!"store: {bufSum ((mkProg bufSize (storeLoop bufSize 100000)).exec fuel [] [])}"
  | ["store", n] =>
    IO.println s!"store: {bufSum ((mkProg bufSize (storeLoop bufSize n.toInt!)).exec fuel [] [])}"
  | ["call"] => IO.println s!"call: {bufSum ((mkProg bufSize (callLoop bufSize 100000)).exec fuel [] [])}"
  | ["crc"] =>
    let r := retVal ((mkProg bufSize (crcMain bufSize)).exec fuel [] [])
    IO.println s!"crc: {r} (native {(crcNative 65536).toNat})"
  | ["ref", n] => IO.println s!"ref store: {refStore n.toInt!}"
  | _ => IO.println "baseline"
  let t1 ← IO.monoMsNow
  IO.println s!"{t1 - t0} ms"
