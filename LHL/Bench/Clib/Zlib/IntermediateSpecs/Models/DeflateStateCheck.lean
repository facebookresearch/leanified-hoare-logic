-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `deflateStateCheck`: definitions

The definitions filed under `DeflateStateCheck` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateStateCheck.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStateCheck
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def result (state : Globals) (strm : Int) : Int :=
  if strm = 0 then 1
  else if PutByte.cell state (strm + ZStream.zalloc) = 0 then 1
  else if PutByte.cell state (strm + ZStream.zfree) = 0 then 1
  else
    let statePtr := PutByte.cell state (strm + ZStream.state)
    if statePtr = 0 then 1
    else if PutByte.cell state (statePtr + DeflateState.strm) ≠ strm then 1
    else if PutByte.cell state (statePtr + DeflateState.status) = DeflateState.INIT_STATE ∨
        PutByte.cell state (statePtr + DeflateState.status) = DeflateState.BUSY_STATE ∨
        PutByte.cell state (statePtr + DeflateState.status) = DeflateState.FINISH_STATE
      then 0
    else 1

def Ready (state : Globals) (strm : Int) : Prop :=
  strm = 0 ∨
    (PutByte.ValidRead state strm ZStream.size ∧
      (PutByte.cell state (strm + ZStream.zalloc) = 0 ∨
       PutByte.cell state (strm + ZStream.zfree) = 0 ∨
       PutByte.cell state (strm + ZStream.state) = 0 ∨
       PutByte.ValidRead state (PutByte.cell state (strm + ZStream.state)) DeflateState.size))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateStateCheck
end
