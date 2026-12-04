-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrStoredBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Huffman

/-!
# `tr_stored_block`: contract

The contract of `TrStoredBlock`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrStoredBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, buf, storedLen, last] =>
        Ready state statePtr buf storedLen last
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, buf, storedLen, last] =>
        final = effect state statePtr buf storedLen last
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrStoredBlock
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrStoredBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `_tr_stored_block(s, buf, stored_len, last)` appends a stored block of the
`stored_len` bytes at `buf`, final iff `last`: the type bits, zero bits to the
byte boundary, LEN, NLEN, the bytes (`storedBlock`); the stream then ends on a
byte boundary. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, buf, storedLen, last] =>
        Functional.Output.Room state statePtr (storedLen.toNat + 7) ∧
          Functional.Output.Canonical state statePtr ∧
          (last = 0 ∨ last = 1) ∧ 0 ≤ storedLen ∧ storedLen < 65536 ∧
          (storedLen ≠ 0 →
            RegionValid state buf storedLen ∧
              Disjoint buf storedLen (Functional.Output.pendingBuf state statePtr)
                (Functional.Output.pendingCount state statePtr + storedLen + 7) ∧
              Disjoint buf storedLen statePtr DeflateState.size)
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, buf, storedLen, last] =>
        Functional.Output.Appends state final statePtr
            (Functional.lsbBits last.toNat 3 ++
              Functional.Huffman.storedBlock (Functional.Output.bits state statePtr).length
                (Functional.bytesNat ((region state buf storedLen).map Functional.lowByte)))
            (storedLen.toNat + 7) ∧
          Functional.Output.Aligned final statePtr
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrStoredBlock
end
