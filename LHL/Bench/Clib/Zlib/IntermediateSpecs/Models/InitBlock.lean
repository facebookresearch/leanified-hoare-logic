-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `init_block`: definitions

The definitions filed under `InitBlock` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/InitBlock.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InitBlock
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def clearTreeFrequencies (state : Globals) (statePtr base : Int) : Nat → Globals
  | 0 => state
  | count + 1 =>
      PutByte.setCell (clearTreeFrequencies state statePtr base count)
        (statePtr + base + Int.ofNat count * DeflateState.ctDataCells) 0

def effect (state : Globals) (statePtr : Int) : Globals :=
  let literals := clearTreeFrequencies state statePtr DeflateState.dynLtree 286
  let distances := clearTreeFrequencies literals statePtr DeflateState.dynDtree 30
  let bitLengths := clearTreeFrequencies distances statePtr DeflateState.blTree 19
  let endBlock := PutByte.setCell bitLengths
    (statePtr + DeflateState.dynLtree + 256 * DeflateState.ctDataCells) 1
  let optLen := PutByte.setCell endBlock (statePtr + DeflateState.optLen) 0
  let staticLen := PutByte.setCell optLen (statePtr + DeflateState.staticLen) 0
  let symNext := PutByte.setCell staticLen (statePtr + DeflateState.symNext) 0
  PutByte.setCell symNext (statePtr + DeflateState.matchesField) 0

def Ready (state : Globals) (statePtr : Int) : Prop :=
  PutByte.ValidWrite state (statePtr + DeflateState.dynLtree)
      (286 * DeflateState.ctDataCells) ∧
    PutByte.ValidWrite state (statePtr + DeflateState.dynDtree)
      (30 * DeflateState.ctDataCells) ∧
    PutByte.ValidWrite state (statePtr + DeflateState.blTree)
      (19 * DeflateState.ctDataCells) ∧
    PutByte.ValidWrite state
      (statePtr + DeflateState.dynLtree + 256 * DeflateState.ctDataCells) 1 ∧
    PutByte.ValidWrite state (statePtr + DeflateState.optLen) 1 ∧
    PutByte.ValidWrite state (statePtr + DeflateState.staticLen) 1 ∧
    PutByte.ValidWrite state (statePtr + DeflateState.symNext) 1 ∧
    PutByte.ValidWrite state (statePtr + DeflateState.matchesField) 1
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InitBlock
end
