-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `inflateResetKeep`: definitions

The definitions filed under `InflateResetKeep` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/InflateResetKeep.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateResetKeep
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def successEffect (state : Globals) (strm statePtr : Int) : Globals :=
  let totalIn := PutByte.setCell state (strm + ZStream.totalIn) 0
  let totalOut := PutByte.setCell totalIn (strm + ZStream.totalOut) 0
  let total := PutByte.setCell totalOut (statePtr + InflateState.total) 0
  let msg := PutByte.setCell total (strm + ZStream.msg) 0
  let wrap := PutByte.cell msg (statePtr + InflateState.wrap)
  let adler :=
    if wrap ≠ 0 then
      PutByte.setCell msg (strm + ZStream.adler) (BV.binaryTotal 32 .and wrap 1)
    else msg
  let mode := PutByte.setCell adler (statePtr + InflateState.mode) InflateState.HEAD
  let last := PutByte.setCell mode (statePtr + InflateState.last) 0
  let havedict := PutByte.setCell last (statePtr + InflateState.havedict) 0
  let flags := PutByte.setCell havedict (statePtr + InflateState.flags) (-1)
  let dmax := PutByte.setCell flags (statePtr + InflateState.dmax) 32768
  let head := PutByte.setCell dmax (statePtr + InflateState.head) 0
  let hold := PutByte.setCell head (statePtr + InflateState.hold) 0
  let bits := PutByte.setCell hold (statePtr + InflateState.bits) 0
  let codes := statePtr + InflateState.codesBase
  let lencode := PutByte.setCell bits (statePtr + InflateState.lencode) codes
  let distcode := PutByte.setCell lencode (statePtr + InflateState.distcode) codes
  let next := PutByte.setCell distcode (statePtr + InflateState.next) codes
  let sane := PutByte.setCell next (statePtr + InflateState.sane) 1
  PutByte.setCell sane (statePtr + InflateState.back) (-1)

def effect (state : Globals) (strm : Int) : Globals :=
  if InflateStateCheck.result state strm = 0 then
    successEffect state strm (PutByte.cell state (strm + ZStream.state))
  else state

def result (state : Globals) (strm : Int) : Int :=
  if InflateStateCheck.result state strm = 0 then Constants.Z_OK
  else Constants.Z_STREAM_ERROR

def Ready (state : Globals) (strm : Int) : Prop :=
  InflateStateCheck.Ready state strm ∧
    (InflateStateCheck.result state strm = 0 →
      PutByte.ValidWrite state strm ZStream.size ∧
        PutByte.ValidWrite state (PutByte.cell state (strm + ZStream.state)) InflateState.size)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateResetKeep
end
