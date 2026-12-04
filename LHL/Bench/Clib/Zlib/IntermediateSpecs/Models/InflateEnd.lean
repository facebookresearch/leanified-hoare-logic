-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `inflateEnd`: definitions

The definitions filed under `InflateEnd` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/InflateEnd.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateEnd
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def effect (state : Globals) (strm : Int) : Globals :=
  if InflateStateCheck.result state strm = 0 then
    PutByte.setCell state (strm + ZStream.state) 0
  else state

def result (state : Globals) (strm : Int) : Int :=
  if InflateStateCheck.result state strm = 0 then Constants.Z_OK
  else Constants.Z_STREAM_ERROR

def Ready (state : Globals) (strm : Int) : Prop :=
  InflateStateCheck.Ready state strm ∧
    (InflateStateCheck.result state strm = 0 →
      PutByte.ValidWrite state strm ZStream.size ∧
        PutByte.ValidRead state (PutByte.cell state (strm + ZStream.state)) InflateState.size)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateEnd
end
