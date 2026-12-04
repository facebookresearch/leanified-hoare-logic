-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InitBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Huffman

/-!
# `init_block`: contract

The contract of `InitBlock`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InitBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => Ready state statePtr
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] => final = effect state statePtr
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := VoidSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InitBlock
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InitBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `init_block(s)` starts an empty block (`FreshBlock`); it changes only the
trees' frequencies and the block counters. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr] => RegionValid state statePtr DeflateState.size
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr] =>
        Functional.Huffman.FreshBlock final statePtr ∧
          Functional.MemOnly state final (Functional.Huffman.BlockStatCells statePtr)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InitBlock
end
