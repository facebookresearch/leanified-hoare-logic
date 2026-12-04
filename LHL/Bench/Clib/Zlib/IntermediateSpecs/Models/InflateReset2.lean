-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateReset
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateStateCheck
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `inflateReset2`: definitions

The definitions filed under `InflateReset2` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/InflateReset2.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def normalizeWindowBits (windowBits : Int) : Option (Int × Int) :=
  let normalized :=
    if windowBits < 0 then
      if windowBits < -15 then none else some (0, -windowBits)
    else
      let wrap := windowBits / 16 + 5
      let bits := if windowBits < 48 then BV.binaryTotal 32 .and windowBits 15
        else windowBits
      some (wrap, bits)
  match normalized with
  | none => none
  | some (wrap, bits) =>
      if bits ≠ 0 ∧ (bits < 8 ∨ 15 < bits) then none
      else some (wrap, bits)

def prepared (state : Globals) (statePtr wrap bits : Int) : Globals :=
  let windowCleared :=
    if PutByte.cell state (statePtr + InflateState.window) ≠ 0 ∧
        BV.relation 32 .eq (PutByte.cell state (statePtr + InflateState.wbits)) bits = false
    then PutByte.setCell state (statePtr + InflateState.window) 0
    else state
  let withWrap := PutByte.setCell windowCleared (statePtr + InflateState.wrap) wrap
  PutByte.setCell withWrap (statePtr + InflateState.wbits) (BV.norm 32 bits)

def effect (state : Globals) (strm windowBits : Int) : Globals :=
  if InflateStateCheck.result state strm ≠ 0 then state
  else
    match normalizeWindowBits windowBits with
    | none => state
    | some (wrap, bits) =>
        let statePtr := PutByte.cell state (strm + ZStream.state)
        InflateReset.effect (prepared state statePtr wrap bits) strm

def result (state : Globals) (strm windowBits : Int) : Int :=
  if InflateStateCheck.result state strm ≠ 0 then Constants.Z_STREAM_ERROR
  else match normalizeWindowBits windowBits with
    | none => Constants.Z_STREAM_ERROR
    | some (wrap, bits) =>
        let statePtr := PutByte.cell state (strm + ZStream.state)
        InflateReset.result (prepared state statePtr wrap bits) strm

def Ready (state : Globals) (strm windowBits : Int) : Prop :=
  InflateStateCheck.Ready state strm ∧
    (InflateStateCheck.result state strm = 0 →
      PutByte.ValidWrite state strm ZStream.size ∧
        let statePtr := PutByte.cell state (strm + ZStream.state)
        PutByte.ValidWrite state statePtr InflateState.size ∧
          ∀ wrap bits, normalizeWindowBits windowBits = some (wrap, bits) →
            InflateReset.Ready (prepared state statePtr wrap bits) strm)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateReset2
end
