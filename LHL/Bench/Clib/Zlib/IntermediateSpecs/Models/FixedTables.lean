-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateTable
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `fixedtables`: definitions

The definitions filed under `FixedTables` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/FixedTables.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.FixedTables
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def MemoryFrame (before after : Globals) : Prop :=
  before.vars = after.vars ∧
    (∀ name, name ≠ "mem" -> after.arrs name = before.arrs name) ∧
    (memory after).length = (memory before).length

/-- Every cell `fixedtables` may modify: -/
def WriteFootprint (before : Globals) (statePtr address : Int) : Prop :=
  InflateTable.AddressInRegion address statePtr InflateState.size ∨
    InflateTable.AddressInRegion address (before.vars "heap_top") 32

def ExactMemoryFrame (before after : Globals) (statePtr : Int) : Prop :=
  ∀ address, ¬ WriteFootprint before statePtr address →
    PutByte.cell after address = PutByte.cell before address

def StateWriteFootprint (statePtr address : Int) : Prop :=
  InflateTable.AddressInRegion address
      (statePtr + InflateState.lencode) 1 ∨
    InflateTable.AddressInRegion address
      (statePtr + InflateState.distcode) 1 ∨
    InflateTable.AddressInRegion address
      (statePtr + InflateState.lenbits) 1 ∨
    InflateTable.AddressInRegion address
      (statePtr + InflateState.distbits) 1 ∨
    InflateTable.AddressInRegion address
      (statePtr + InflateState.lensBase) InflateState.lensCount ∨
    InflateTable.AddressInRegion address
      (statePtr + InflateState.workBase) InflateState.workCount ∨
    InflateTable.AddressInRegion address
      (statePtr + InflateState.codesBase) InflateState.codesCells

def StrongWriteFootprint (before : Globals) (statePtr address : Int) : Prop :=
  StateWriteFootprint statePtr address ∨
    InflateTable.AddressInRegion address (before.vars "heap_top") 32

def StrongExactMemoryFrame (before after : Globals) (statePtr : Int) : Prop :=
  ∀ address, ¬ StrongWriteFootprint before statePtr address →
    PutByte.cell after address = PutByte.cell before address

def CompleteTableInvariant (state : Globals) (base : Int) (root : Nat)
    (lengths : List Nat) (kind : Int) : Prop :=
  InflateTable.DecodeTableRep state base root lengths kind ∧
    InflateTable.RootEntryBitsValid state base root ∧
    InflateTable.SubtableEntryBitsValid state base root lengths ∧
    InflateTable.SubtableRegionsValid state base root lengths kind ∧
    InflateTable.RootPrefixProgress state base root lengths ∧
    InflateTable.SubtablePrefixProgress state base root lengths ∧
    InflateTable.SubtableLinksBounded state base root lengths

def lensValue (index : Nat) : Int :=
  if index < 32 then 5
  else if index < 144 then 8
  else if index < 256 then 9
  else if index < 280 then 7
  else 8

def Ready (state : Globals) (statePtr : Int) : Prop :=
  RegionValid state statePtr InflateState.size ∧
    StaticMemory.firstFree <= statePtr ∧
    statePtr + InflateState.size <= state.vars "heap_top" ∧
    GenBitlen.ArenaReady state ∧
    state.vars "heap_top" + 32 <= state.vars "mem_cap"

def Post (before after : Globals) (statePtr : Int) : Prop :=
  MemoryFrame before after ∧
    ExactMemoryFrame before after statePtr ∧
    PutByte.cell after (statePtr + InflateState.lencode) =
      statePtr + InflateState.codesBase ∧
    PutByte.cell after (statePtr + InflateState.lenbits) = 9 ∧
    PutByte.cell after (statePtr + InflateState.distbits) = 5 ∧
    let dist := PutByte.cell after (statePtr + InflateState.distcode)
    statePtr + InflateState.codesBase <= dist ∧
      dist < statePtr + InflateState.codesBase + InflateState.codesCells ∧
      dist + InflateState.enoughDists * InflateState.codeCells ≤
        statePtr + InflateState.back ∧
      CompleteTableInvariant after (statePtr + InflateState.codesBase) 9
        ZlibFormat.fixedLiteralLengths InflateTable.LENS ∧
      CompleteTableInvariant after dist 5
        ZlibFormat.fixedDistanceLengths InflateTable.DISTS ∧
      (∀ index, index < 288 ->
        BV.norm 16 (PutByte.cell after
          (statePtr + InflateState.lensBase + Int.ofNat index)) =
            lensValue index)

def StrongPost (before after : Globals) (statePtr : Int) : Prop :=
  Post before after statePtr ∧ StrongExactMemoryFrame before after statePtr
end LHL.Bench.Clib.Zlib.IntermediateSpecs.FixedTables
end
