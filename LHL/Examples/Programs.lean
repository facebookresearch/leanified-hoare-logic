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
  Example programs: one per family of constructs, each with its
  specification.  Imports only `LHL.Core` and `LHL.Notation`, so that a
  proof about them sees nothing else (the opsem arm, `LHL/Opsem/`).  Their
  well-formedness, decided by the verified checker, is in
  `LHL/Examples/ProgramsWf.lean`; proofs about them are in
  `LHL/Examples/Proofs.lean`.

  | Program | Shows |
  |---|---|
  | `arrayMax`, `arrayMaxBuggy` | textbook loop over an input array; buggy twin |
  | `svSafe`, `svBug` | SV-COMP style `havoc`/`assume`/`assert` |
  | `factProg` | recursion, `retv`, `lcall` |
  | `clampProg` | a library function with a `Contract` and a caller |
  | `bytesProg` | C-style bit-vector code writing and reading a `mem` array |
  | `counterProg` | globals: `havocG`, `gassign`, void `call`, `main` returning a value |
  | `searchProg` | short-circuit guard, early `retv` from a loop, `ret` |
  | `divProg` | a division-by-zero fault |
  | `noValProg` | `lcall` of a procedure that returns no value |
  | `vacuousProg` | `assume false` discards every execution |
  | `bad*` | programs the checker rejects |
-/

import LHL.Notation

namespace LHL.Examples

/-- The specification of a program whose only obligation is safety. -/
def safetySpec : Spec := ⟨fun _ => True, fun _ _ => True⟩

/-! ## Textbook: maximum of an array -/

/-- `m := max a[0..n)`.  `n` is a global input; `a` has `n` cells. -/
def arrayMaxBody : Cmd :=
  "m" ::= A "a" 0 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "n") (
    WHEN (A "a" (V "i") >? V "m") ("m" ::= A "a" (V "i")) ;;
    "i" ::= V "i" + 1)

def arrayMax : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["m", "i"] arrayMaxBody)]
  main := "main"

/-- Seeded with `0` instead of `a[0]`: wrong on all-negative arrays. -/
def arrayMaxBuggy : Program :=
  { arrayMax with
    procs := [("main", proc [] ["m", "i"]
      ("m" ::= 0 ;;
       "i" ::= 0 ;;
       WHILE (V "i" <? G "n") (
         WHEN (A "a" (V "i") >? V "m") ("m" ::= A "a" (V "i")) ;;
         "i" ::= V "i" + 1)))] }

/-- `m` (a local of `main`, visible in the final state) is an element of
    `a` and bounds every element; `a` is unchanged. -/
def arrayMaxSpec : Spec where
  pre := fun σ => 1 ≤ σ.gv "n"
  post := fun σ₀ e =>
    let a := σ₀.arr "a"
    let m := e.state.lv "m"
    (∀ v ∈ a, v ≤ m) ∧ m ∈ a ∧ e.state.arr "a" = a

/-! ## SV-COMP style: nondeterminism and assertions -/

def svBody (bound : Int) : Cmd :=
  HAVOC "x" ;;
  ASSUME (0 <=? V "x" &&? V "x" <? 100) ;;
  "y" ::= V "x" * 2 ;;
  ASSERT (V "y" <? .lit bound)

/-- `y = 2x < 200` for `0 ≤ x < 100`: safe. -/
def svSafe : Program where
  ints := []
  arrays := []
  procs := [("main", proc [] ["x", "y"] (svBody 200))]
  main := "main"

/-- The same with a bound of `100`: the assertion fails for `x = 50`. -/
def svBug : Program :=
  { svSafe with procs := [("main", proc [] ["x", "y"] (svBody 100))] }

/-! ## Recursion with return values -/

def factorial : Nat → Int
  | 0 => 1
  | n + 1 => (n + 1 : Int) * factorial n

def factProc : Proc :=
  proc ["n"] ["r"]
    (IF (V "n" <=? 0) (RETURN 1)
      ("r" ::= CALL "fact" [V "n" - 1] ;;
       RETURN (V "n" * V "r")))

def factProg : Program where
  ints := ["k", "out"]
  arrays := []
  procs := [("fact", factProc),
            ("main", proc [] ["t"] ("t" ::= CALL "fact" [G "k"] ;; G "out" ::= V "t"))]
  main := "main"

/-- The contract of `fact`: on `n ≥ 0` it returns `n!` and changes no
    global. -/
def factSpec : Contract :=
  .returning (fun (_, args) => ∃ n, args = [n] ∧ 0 ≤ n)
    (fun (γ, args) v γ' => ∃ n, args = [n] ∧ v = factorial n.toNat ∧ γ' = γ)

def factMainSpec : Spec where
  pre := fun σ => 0 ≤ σ.gv "k"
  post := fun σ₀ e => e.state.gv "out" = factorial (σ₀.gv "k").toNat

/-! ## A library function with a contract, and its caller -/

/-- `clamp(x, lo, hi)`, as a C function. -/
def clampProc : Proc :=
  proc ["x", "lo", "hi"] []
    (IF (V "x" <? V "lo") (RETURN (V "lo"))
      (IF (V "x" >? V "hi") (RETURN (V "hi")) (RETURN (V "x"))))

/-- The contract of `clamp`: for `lo ≤ hi`, the result is in `[lo, hi]`
    and equals `x` when `x` is; no global changes. -/
def clampSpec : Contract :=
  .returning (fun (_, args) => ∃ x lo hi, args = [x, lo, hi] ∧ lo ≤ hi)
    (fun (γ, args) v γ' => ∃ x lo hi, args = [x, lo, hi] ∧
      lo ≤ v ∧ v ≤ hi ∧ (lo ≤ x → x ≤ hi → v = x) ∧ γ' = γ)

def clampProg : Program where
  ints := ["g", "out"]
  arrays := []
  procs := [("clamp", clampProc),
            ("main", proc [] ["t"] ("t" ::= CALL "clamp" [G "g", 0, 255] ;; G "out" ::= V "t"))]
  main := "main"

def clampMainSpec : Spec where
  pre := fun _ => True
  post := fun _ e => 0 ≤ e.state.gv "out" ∧ e.state.gv "out" ≤ 255

/-! ## C-style bit-vector code over a byte array -/

/-- `void write32(p, v)`: store the 32-bit `v` little-endian at `mem[p..p+4)`. -/
def write32 : Proc :=
  proc ["p", "v"] []
    (A "mem" (V "p") ::= BV.cast 8 (V "v") ;;
     A "mem" (V "p" + 1) ::= BV.cast 8 (BV.lshr 32 (V "v") 8) ;;
     A "mem" (V "p" + 2) ::= BV.cast 8 (BV.lshr 32 (V "v") 16) ;;
     A "mem" (V "p" + 3) ::= BV.cast 8 (BV.lshr 32 (V "v") 24))

/-- `uint32_t read32(p)`. -/
def read32 : Proc :=
  proc ["p"] []
    (RETURN (BV.bor 32
      (BV.bor 32 (A "mem" (V "p")) (BV.shl 32 (A "mem" (V "p" + 1)) 8))
      (BV.bor 32 (BV.shl 32 (A "mem" (V "p" + 2)) 16) (BV.shl 32 (A "mem" (V "p" + 3)) 24))))

/-- Writes a constant at `buf`, reads it back, and checks it. -/
def bytesProg : Program where
  ints := ["size", "buf"]
  arrays := [("mem", G "size")]
  procs := [("write32", write32), ("read32", read32),
            ("main", proc [] ["r"]
              (CALL "write32" [G "buf", BV.lit 32 0x12345678] ;;
               "r" ::= CALL "read32" [G "buf"] ;;
               ASSERT (BV.eq 32 (V "r") (BV.lit 32 0x12345678))))]
  main := "main"

/-- Byte `k` (little-endian) of a 32-bit value. -/
def byteOf (v : Int) (k : Nat) : Int := (v / 2 ^ (8 * k)) % 256

/-- `mem` after `write32(p, v)`. -/
def write32Mem (mem : List Int) (p v : Int) : List Int :=
  (((mem.set p.toNat (byteOf v 0)).set (p + 1).toNat (byteOf v 1)).set
    (p + 2).toNat (byteOf v 2)).set (p + 3).toNat (byteOf v 3)

/-- The contract of `write32`: for a 32-bit `v` and four cells in bounds,
    it sets the four cells to the bytes of `v` and changes nothing else. -/
def write32Spec : Contract :=
  .void (fun (γ, args) => ∃ p v, args = [p, v] ∧ 0 ≤ p ∧ p + 4 ≤ (γ.arr "mem").length ∧
          0 ≤ v ∧ v < 2 ^ 32)
    (fun (γ, args) γ' => ∃ p v, args = [p, v] ∧
      γ' = { γ with arrs := upd γ.arrs "mem" (write32Mem (γ.arr "mem") p v) })

def bytesSpec : Spec where
  pre := fun σ => 0 ≤ σ.gv "buf" ∧ σ.gv "buf" + 4 ≤ σ.gv "size"
  post := fun _ _ => True

/-! ## Globals, void calls, and a value returned by `main` -/

def incr : Proc := proc [] [] (G "g" ::= G "g" + 1)

def counterProg : Program where
  ints := ["g", "h"]
  arrays := []
  procs := [("incr", incr),
            ("main", proc [] []
              (HAVOCG "h" ;; G "g" ::= 0 ;; CALL "incr" [] ;; CALL "incr" [] ;;
               RETURN (G "g")))]
  main := "main"

/-- `main` returns `2` and leaves `g = 2`. -/
def counterSpec : Spec where
  pre := fun _ => True
  post := fun _ e => e.retVal = some 2 ∧ e.state.gv "g" = 2

/-! ## Short-circuit guards and early returns -/

/-- `find(x)`: the first index of `x` in `a[0..n)`, or `-1`. -/
def searchFind : Proc :=
  proc ["x"] ["i"]
    ("i" ::= 0 ;;
     WHILE (V "i" <? G "n" &&? A "a" (V "i") !=? V "x") ("i" ::= V "i" + 1) ;;
     IF (V "i" <? G "n") (RETURN (V "i")) (RETURN (-1)))

/-- Records whether `0` occurs; `main` leaves by `ret`. -/
def searchProg : Program where
  ints := ["n", "found"]
  arrays := [("a", G "n")]
  procs := [("find", searchFind),
            ("main", proc [] ["j"]
              ("j" ::= CALL "find" [0] ;;
               IF (V "j" >=? 0) (G "found" ::= 1 ;; RET) (G "found" ::= 0)))]
  main := "main"

/-! ## Faults -/

/-- `100 / d` faults when the input `d` is `0`. -/
def divProg : Program where
  ints := ["d"]
  arrays := []
  procs := [("main", proc [] ["x"] ("x" ::= 100 / G "d"))]
  main := "main"

/-- `f` falls off its end: its value is used, so the call faults. -/
def noValProg : Program where
  ints := []
  arrays := []
  procs := [("f", proc [] [] SKIP),
            ("main", proc [] ["x"] ("x" ::= CALL "f" []))]
  main := "main"

/-- `assume false` discards every execution: any postcondition holds. -/
def vacuousProg : Program where
  ints := []
  arrays := []
  procs := [("main", proc [] [] (ASSUME .ff ;; ASSERT .ff))]
  main := "main"

/-! ## Programs the checker rejects -/

/-- `y` is not in scope. -/
def badScope : Program :=
  { ints := [], arrays := [], main := "main",
    procs := [("main", proc [] ["x"] ("x" ::= V "y"))] }

/-- `f` takes one argument, called with two. -/
def badArity : Program :=
  { ints := [], arrays := [], main := "main",
    procs := [("f", proc ["a"] [] SKIP), ("main", proc [] [] (CALL "f" [1, 2]))] }

/-- An array size that reads an array. -/
def badSize : Program :=
  { ints := ["n"], arrays := [("a", G "n"), ("b", A "a" 0)], main := "main",
    procs := [("main", proc [] [] SKIP)] }

/-- `x` declared twice. -/
def badDup : Program :=
  { ints := [], arrays := [], main := "main",
    procs := [("main", proc [] ["x", "x"] SKIP)] }

/-- No `main`. -/
def badMain : Program :=
  { ints := [], arrays := [], main := "main", procs := [("f", proc [] [] SKIP)] }

end LHL.Examples
