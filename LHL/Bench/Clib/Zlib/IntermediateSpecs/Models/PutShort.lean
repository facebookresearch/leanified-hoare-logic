-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `put_short`: definitions

The definitions filed under `PutShort` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/PutShort.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShort
open LHL LHL.Bench.Clib
def low (value : Int) : Int := BV.binaryTotal 16 .and value 255

def high (value : Int) : Int :=
  BV.binaryTotal 16 .lshr (BV.norm 16 value) 8

def effect (state : Globals) (statePtr value : Int) : Globals :=
  PutByte.effect (PutByte.effect state statePtr (low value))
    statePtr (high value)

def Ready (state : Globals) (statePtr value : Int) : Prop :=
  PutByte.Ready state statePtr ∧
    PutByte.Ready (PutByte.effect state statePtr (low value)) statePtr
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutShort
end
