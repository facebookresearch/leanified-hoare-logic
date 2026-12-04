-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateResetKeep
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `inflateReset`: definitions

The definitions filed under `InflateReset` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/InflateReset.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def effect (state : Globals) (strm : Int) : Globals :=
  if InflateStateCheck.result state strm = 0 then
    let statePtr := PutByte.cell state (strm + ZStream.state)
    let wsize := PutByte.setCell state (statePtr + InflateState.wsize) 0
    let whave := PutByte.setCell wsize (statePtr + InflateState.whave) 0
    let wnext := PutByte.setCell whave (statePtr + InflateState.wnext) 0
    InflateResetKeep.effect wnext strm
  else state

def result (state : Globals) (strm : Int) : Int :=
  if InflateStateCheck.result state strm = 0 then
    let statePtr := PutByte.cell state (strm + ZStream.state)
    let wsize := PutByte.setCell state (statePtr + InflateState.wsize) 0
    let whave := PutByte.setCell wsize (statePtr + InflateState.whave) 0
    let wnext := PutByte.setCell whave (statePtr + InflateState.wnext) 0
    InflateResetKeep.result wnext strm
  else Constants.Z_STREAM_ERROR

def Ready (state : Globals) (strm : Int) : Prop :=
  InflateStateCheck.Ready state strm ∧
    (InflateStateCheck.result state strm = 0 →
      PutByte.ValidWrite state strm ZStream.size ∧
        let statePtr := PutByte.cell state (strm + ZStream.state)
        PutByte.ValidWrite state statePtr InflateState.size ∧
          let wsize := PutByte.setCell state (statePtr + InflateState.wsize) 0
          let whave := PutByte.setCell wsize (statePtr + InflateState.whave) 0
          let wnext := PutByte.setCell whave (statePtr + InflateState.wnext) 0
          InflateResetKeep.Ready wnext strm)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset
end
