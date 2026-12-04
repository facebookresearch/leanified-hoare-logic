-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB

/-!
# `put_byte`: definitions

The definitions filed under `PutByte` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/PutByte.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
def cell (state : Globals) (address : Int) : Int :=
  (memory state).getD address.toNat 0

/-- Update one already-allocated memory cell.  The phase predicates below use
this pure form to describe the two stores performed by `roundTripMain`; -/
def setCell (state : Globals) (address value : Int) : Globals :=
  state.putArr "mem" ((memory state).set address.toNat value)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def ValidRead (state : Globals) (base length : Int) : Prop :=
  RegionValid state base length

def ValidWrite (state : Globals) (base length : Int) : Prop :=
  RegionValid state base length

def pendingBufAddr (statePtr : Int) : Int :=
  statePtr + DeflateState.pendingBuf

def pendingAddr (statePtr : Int) : Int :=
  statePtr + DeflateState.pending
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def lowByte (value : Int) : Int := BV.norm 8 value

def effect (state : Globals) (statePtr value : Int) : Globals :=
  let destination := cell state (pendingBufAddr statePtr) +
    cell state (pendingAddr statePtr)
  let written := setCell state destination (lowByte value)
  setCell written (pendingAddr statePtr)
    (BV.binaryTotal 64 .add (cell written (pendingAddr statePtr)) 1)

def Ready (state : Globals) (statePtr : Int) : Prop :=
  ValidRead state (pendingBufAddr statePtr) 1 ∧
    ValidRead state (pendingAddr statePtr) 1 ∧
    ValidWrite state
      (cell state (pendingBufAddr statePtr) + cell state (pendingAddr statePtr)) 1
end LHL.Bench.Clib.Zlib.IntermediateSpecs.PutByte
end
