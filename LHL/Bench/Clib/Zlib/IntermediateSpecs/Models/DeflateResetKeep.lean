-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.TrInitStored

/-!
# `deflateResetKeep`: definitions

The definitions filed under `DeflateResetKeep` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/DeflateResetKeep.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateResetKeep
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def successPrefix (state : Globals) (strm statePtr : Int) : Globals :=
  let totalIn := PutByte.setCell state (strm + ZStream.totalIn) 0
  let totalOut := PutByte.setCell totalIn (strm + ZStream.totalOut) 0
  let msg := PutByte.setCell totalOut (strm + ZStream.msg) 0
  let dataType := PutByte.setCell msg (strm + ZStream.dataType) Constants.Z_UNKNOWN
  let pending := PutByte.setCell dataType (statePtr + DeflateState.pending) 0
  let pendingOut := PutByte.setCell pending (statePtr + DeflateState.pendingOut)
    (PutByte.cell pending (statePtr + DeflateState.pendingBuf))
  let wrap := PutByte.cell pendingOut (statePtr + DeflateState.wrap)
  let normalizedWrap :=
    if wrap < 0 then PutByte.setCell pendingOut (statePtr + DeflateState.wrap) (-wrap)
    else pendingOut
  let status := PutByte.setCell normalizedWrap (statePtr + DeflateState.status)
    DeflateState.INIT_STATE
  let adler := PutByte.setCell status (strm + ZStream.adler) 1
  PutByte.setCell adler (statePtr + DeflateState.lastFlush) (-2)

def effect (state : Globals) (strm : Int) : Globals :=
  if DeflateStateCheck.result state strm = 0 then
    let statePtr := PutByte.cell state (strm + ZStream.state)
    let prepared := successPrefix state strm statePtr
    TrInitStored.effect prepared statePtr
  else state

def result (state : Globals) (strm : Int) : Int :=
  if DeflateStateCheck.result state strm = 0 then Constants.Z_OK
  else Constants.Z_STREAM_ERROR

def Ready (state : Globals) (strm : Int) : Prop :=
  DeflateStateCheck.Ready state strm ∧
    (DeflateStateCheck.result state strm = 0 →
      PutByte.ValidWrite state strm ZStream.size ∧
        let statePtr := PutByte.cell state (strm + ZStream.state)
        PutByte.ValidWrite state statePtr DeflateState.size ∧
          let prepared := successPrefix state strm statePtr
          TrInitStored.Ready prepared statePtr)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateResetKeep
end
