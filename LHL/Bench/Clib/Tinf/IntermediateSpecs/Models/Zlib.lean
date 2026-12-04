-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.IntermediateSpecs.Models.Blocks

/-!
# Exact models of `tinf_adler32` and `tinf_zlib_uncompress`

`adlerM` is the checksum as `adler32.c` computes it, independently of the
unrolling: per byte `s1 += byte; s2 += s1` in 32-bit arithmetic, both reduced
modulo `A32_BASE` after every chunk of `A32_NMAX` bytes. `ZlibRun` is the
wrapper: the header checks, the trailer read, a run of `tinf_uncompress`
(`UncompressRun`), the checksum of what it wrote.
-/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
/-! ## `tinf_adler32` (adler32.c:36-95) -/

/-- `s1 += buf[j]; s2 += s1;` -/
def adlerByteM (sums : Int × Int) (byte : Int) : Int × Int :=
  let s1 := BV.binaryTotal 32 .add sums.1 (BV.norm 8 byte)
  (s1, BV.binaryTotal 32 .add sums.2 s1)

/-- One chunk: its bytes added, then both sums reduced modulo `A32_BASE`. -/
def adlerChunkM (sums : Int × Int) (chunk : List Int) : Int × Int :=
  let added := chunk.foldl adlerByteM sums
  (BV.binaryTotal 32 .urem added.1 Adler32.A32_BASE, BV.binaryTotal 32 .urem added.2 Adler32.A32_BASE)

/-- Chunks of `A32_NMAX` bytes. -/
def adlerLoopM (sums : Int × Int) (bytes : List Int) : Int × Int :=
  if bytes = [] then sums
  else adlerLoopM (adlerChunkM sums (bytes.take 5552)) (bytes.drop 5552)
termination_by bytes.length
decreasing_by
  simp only [List.length_drop]
  have : bytes.length ≠ 0 := by simpa [List.length_eq_zero_iff] using ‹¬bytes = []›
  omega

/-- `tinf_adler32(data, length)` on the `length` bytes read. -/
def adlerM (bytes : List Int) : Int :=
  let sums := adlerLoopM (1, 0) bytes
  BV.binaryTotal 32 .or (BV.binaryTotal 32 .shl sums.2 16) sums.1

/-! ## `tinf_zlib_uncompress` (tinfzlib.c:36-95) -/

/-- The header checks of tinfzlib.c:52-75 pass on `cmf` and `flg`. -/
def zlibHeaderOk (cmf flg : Int) : Bool :=
  BV.relation 32 .eq (BV.binaryTotal 32 .urem
      (BV.binaryTotal 32 .add (BV.binaryTotal 32 .mul 256 cmf) flg) 31) 0 &&
    BV.relation 32 .eq (BV.binaryTotal 32 .and cmf 0x0F) 8 &&
    !BV.relation 32 .slt 7 (BV.binaryTotal 32 .lshr cmf 4) &&
    BV.relation 32 .eq (BV.binaryTotal 32 .and flg 0x20) 0

/-- `tinf_zlib_uncompress(dest, destLen, source, sourceLen)` called with the arena
at `heapTop`: its result and the memory after (stack objects included). -/
def ZlibRun (heapTop : Int) (args : List Int) (contents : List Int) (result : Int)
    (final : List Int) : Prop :=
  match args with
  | [dest, destLen, source, sourceLen] =>
      if BV.relation 32 .ult sourceLen 6 then result = TINF_DATA_ERROR ∧ final = contents
      else if !zlibHeaderOk (BV.norm 8 (cell contents source)) (BV.norm 8 (cell contents (source + 1)))
      then result = TINF_DATA_ERROR ∧ final = contents
      else
        let a32 := readBe32M contents (source + BV.binaryTotal 32 .sub sourceLen 4)
        ∃ (res : Int) (c1 : List Int),
          UncompressRun heapTop [dest, destLen, source + 2, BV.binaryTotal 32 .sub sourceLen 6]
            contents res c1 ∧ final = c1 ∧
          (res ≠ TINF_OK → result = TINF_DATA_ERROR) ∧
          (res = TINF_OK →
            let sum := adlerM (slice c1 dest (BV.norm 32 (cell c1 destLen)))
            result = if BV.relation 32 .eq a32 sum then TINF_OK else TINF_DATA_ERROR)
  | _ => False

end LHL.Bench.Clib.Tinf.IntermediateSpecs
