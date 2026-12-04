-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `deflateEnd`: definitions

The definitions filed under `DeflateEnd` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateEnd.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateEnd
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def result (state : Globals) (strm : Int) : Int :=
  if DeflateStateCheck.result state strm ≠ 0 then Constants.Z_STREAM_ERROR
  else
    let statePtr := PutByte.cell state (strm + ZStream.state)
    if PutByte.cell state (statePtr + DeflateState.status) = DeflateState.BUSY_STATE then
      Constants.Z_DATA_ERROR
    else Constants.Z_OK

def effect (state : Globals) (strm : Int) : Globals :=
  if DeflateStateCheck.result state strm = 0 then
    PutByte.setCell state (strm + ZStream.state) 0
  else state

def Ready (state : Globals) (strm : Int) : Prop :=
  DeflateStateCheck.Ready state strm ∧
    (DeflateStateCheck.result state strm = 0 →
      RegionValid state strm ZStream.size ∧
        RegionValid state (PutByte.cell state (strm + ZStream.state)) DeflateState.size)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateEnd
end
