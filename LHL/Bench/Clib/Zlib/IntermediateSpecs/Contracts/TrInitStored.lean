-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrInitStored
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream

/-!
# `tr_init_stored`: contract

The contract of `TrInitStored`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrInitStored
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrInitStored
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrInitStored
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `_tr_init(s)` (the part the stored path reaches) empties the bit buffer,
points the tree descriptors at the dynamic trees and starts an empty block
(`TreesReset`); it changes only those cells. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => RegionValid state statePtr DeflateState.size
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] =>
        Functional.Stream.TreesReset final statePtr ∧
          Functional.MemOnly state final (fun index =>
            Functional.Huffman.BlockStatCells statePtr index ∨
              Functional.At (statePtr + DeflateState.biBuf) index ∨
              Functional.At (statePtr + DeflateState.biValid) index ∨
              Functional.At (statePtr + DeflateState.lDesc) index ∨
              Functional.At (statePtr + DeflateState.dDesc) index ∨
              Functional.At (statePtr + DeflateState.blDesc) index)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrInitStored
end
