-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InitBlock
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `tr_init_stored`: definitions

The definitions filed under `TrInitStored` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/TrInitStored.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.TrInitStored
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def preparedPrefix (state : Globals) (statePtr : Int) : Globals :=
  let biBuf := PutByte.setCell state (statePtr + DeflateState.biBuf) 0
  let biValid := PutByte.setCell biBuf (statePtr + DeflateState.biValid) 0
  let lDesc := PutByte.setCell biValid (statePtr + DeflateState.lDesc)
    (statePtr + DeflateState.dynLtree)
  let dDesc := PutByte.setCell lDesc (statePtr + DeflateState.dDesc)
    (statePtr + DeflateState.dynDtree)
  PutByte.setCell dDesc (statePtr + DeflateState.blDesc)
    (statePtr + DeflateState.blTree)

def effect (state : Globals) (statePtr : Int) : Globals :=
  InitBlock.effect (preparedPrefix state statePtr) statePtr

def Ready (state : Globals) (statePtr : Int) : Prop :=
  PutByte.ValidWrite state (statePtr + DeflateState.biBuf) 1 ∧
    PutByte.ValidWrite state (statePtr + DeflateState.biValid) 1 ∧
    PutByte.ValidWrite state (statePtr + DeflateState.lDesc) 1 ∧
    PutByte.ValidWrite state (statePtr + DeflateState.dDesc) 1 ∧
    PutByte.ValidWrite state (statePtr + DeflateState.blDesc) 1 ∧
    InitBlock.Ready (preparedPrefix state statePtr) statePtr
end LHL.Bench.Clib.Zlib.IntermediateSpecs.TrInitStored
end
