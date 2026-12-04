-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `inflate_table`: definitions

The definitions filed under `InflateTable` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/InflateTable.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateTable
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB LHL.Bench.Clib.Zlib.StaticMemory
structure CodeEntry where
  op : Int
  bits : Int
  value : Int
  deriving DecidableEq, Repr

def tableEntry (state : Globals) (base : Int) (index : Nat) : CodeEntry where
  op := PutByte.cell state (base + Int.ofNat index * InflateState.codeCells)
  bits := PutByte.cell state (base + Int.ofNat index * InflateState.codeCells + 1)
  value := PutByte.cell state (base + Int.ofNat index * InflateState.codeCells + 2)

structure EntryPayload where
  op : Int
  value : Int
  deriving DecidableEq, Repr

def expectedPayload (kind : Int) (symbol : Nat) : EntryPayload :=
  if kind = LHL.Bench.Clib.Zlib.InflateTable.CODES then
    { op := 0, value := Int.ofNat symbol }
  else if kind = LHL.Bench.Clib.Zlib.InflateTable.LENS then
    if symbol < 256 then
      { op := 0, value := Int.ofNat symbol }
    else if symbol = 256 then
      { op := 96, value := 0 }
    else
      { op := lext.getD (symbol - 257) 0,
        value := lbase.getD (symbol - 257) 0 }
  else
    { op := dext.getD symbol 0,
      value := dbase.getD symbol 0 }

def entryHasPayload (entry : CodeEntry) (payload : EntryPayload)
    (bits : Nat) : Prop :=
  entry.op = payload.op ∧ entry.bits = Int.ofNat bits ∧
    entry.value = payload.value

def reversedCode (lengths : List Nat) (symbol : Nat) : Nat :=
  ZlibFormat.reverseBits (ZlibFormat.canonicalCode lengths symbol)
    (lengths.getD symbol 0)

def tableCapacity (kind : Int) : Int :=
  if kind = LHL.Bench.Clib.Zlib.InflateTable.CODES then 128
  else if kind = LHL.Bench.Clib.Zlib.InflateTable.LENS then InflateState.enoughLens
  else if kind = LHL.Bench.Clib.Zlib.InflateTable.DISTS then InflateState.enoughDists
  else 0

def DecodeTableRep (state : Globals) (base : Int) (root : Nat)
    (lengths : List Nat) (kind : Int) : Prop :=
  root ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits.toNat ∧
  ∀ symbol < lengths.length,
    let width := lengths.getD symbol 0
    0 < width → width ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits.toNat →
      if width ≤ root then
        ∀ filler < 2 ^ (root - width),
          entryHasPayload
            (tableEntry state base
              (reversedCode lengths symbol + filler * 2 ^ width))
            (expectedPayload kind symbol) width
      else
        ∃ subBits offset,
          tableEntry state base (reversedCode lengths symbol % 2 ^ root) =
              { op := Int.ofNat subBits, bits := Int.ofNat root,
                value := Int.ofNat offset } ∧
          width - root ≤ subBits ∧
          ∀ filler < 2 ^ (subBits - (width - root)),
            entryHasPayload
              (tableEntry state
                (base + Int.ofNat offset * InflateState.codeCells)
                (reversedCode lengths symbol / 2 ^ root +
                  filler * 2 ^ (width - root)))
              (expectedPayload kind symbol) (width - root)

def RootEntryBitsValid (state : Globals) (base : Int) (root : Nat) : Prop :=
  ∀ index < 2 ^ root,
    0 < (BV.norm 8 (tableEntry state base index).bits).toNat ∧
      (BV.norm 8 (tableEntry state base index).bits).toNat ≤ root

def SubtableEntryBitsValid (state : Globals) (base : Int) (root : Nat)
    (lengths : List Nat) : Prop :=
  ∀ symbol < lengths.length,
    let width := lengths.getD symbol 0
    root < width → width ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits.toNat →
      ∀ subBits offset,
        tableEntry state base (reversedCode lengths symbol % 2 ^ root) =
          { op := Int.ofNat subBits, bits := Int.ofNat root,
            value := Int.ofNat offset } →
        ∀ index < 2 ^ subBits,
          0 < (BV.norm 8
              (tableEntry state
                (base + Int.ofNat offset * InflateState.codeCells) index).bits).toNat ∧
            (BV.norm 8
              (tableEntry state
                (base + Int.ofNat offset * InflateState.codeCells) index).bits).toNat ≤
              subBits

def SubtableRegionsValid (state : Globals) (base : Int) (root : Nat)
    (lengths : List Nat) (kind : Int) : Prop :=
  ∀ symbol < lengths.length,
    let width := lengths.getD symbol 0
    root < width → width ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits.toNat →
      ∀ subBits offset,
        tableEntry state base (reversedCode lengths symbol % 2 ^ root) =
          { op := Int.ofNat subBits, bits := Int.ofNat root,
            value := Int.ofNat offset } →
        offset + 2 ^ subBits ≤ (tableCapacity kind).toNat ∧
          RegionValid state
            (base + Int.ofNat offset * InflateState.codeCells)
            (Int.ofNat (2 ^ subBits) * InflateState.codeCells)

/-- Every second-level region referenced by the finished table lies below the
returned `next` cursor, not merely somewhere inside the total capacity.  -/
def UsedTableBound (state : Globals) (base : Int) (root : Nat)
    (lengths : List Nat) (used : Nat) : Prop :=
  2 ^ root ≤ used ∧
    ∀ symbol < lengths.length,
      let width := lengths.getD symbol 0
      root < width → width ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits.toNat →
        ∀ subBits offset,
          tableEntry state base (reversedCode lengths symbol % 2 ^ root) =
              { op := Int.ofNat subBits, bits := Int.ofNat root,
                value := Int.ofNat offset } →
            offset + 2 ^ subBits ≤ used

def RootPrefixProgress (state : Globals) (base : Int) (root : Nat)
    (lengths : List Nat) : Prop :=
  ∀ symbol < lengths.length,
    let width := lengths.getD symbol 0
    0 < width → width ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits.toNat →
      ∀ prefixWidth < width, prefixWidth < root → ∀ index < 2 ^ root,
        index % 2 ^ prefixWidth =
            reversedCode lengths symbol % 2 ^ prefixWidth →
          prefixWidth <
            (BV.norm 8 (tableEntry state base index).bits).toNat

def SubtablePrefixProgress (state : Globals) (base : Int) (root : Nat)
    (lengths : List Nat) : Prop :=
  ∀ symbol < lengths.length,
    let width := lengths.getD symbol 0
    root < width → width ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits.toNat →
      ∀ subBits offset,
        tableEntry state base (reversedCode lengths symbol % 2 ^ root) =
          { op := Int.ofNat subBits, bits := Int.ofNat root,
            value := Int.ofNat offset } →
        width - root ≤ subBits →
        ∀ prefixWidth < width - root, ∀ index < 2 ^ subBits,
          index % 2 ^ prefixWidth =
              (reversedCode lengths symbol / 2 ^ root) % 2 ^ prefixWidth →
            prefixWidth <
              (BV.norm 8
                (tableEntry state
                  (base + Int.ofNat offset * InflateState.codeCells) index).bits).toNat

def SubtableLinksBounded (state : Globals) (base : Int) (root : Nat)
    (lengths : List Nat) : Prop :=
  ∀ symbol < lengths.length,
    let width := lengths.getD symbol 0
    root < width → width ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits.toNat →
      ∃ subBits offset,
        tableEntry state base (reversedCode lengths symbol % 2 ^ root) =
          { op := Int.ofNat subBits, bits := Int.ofNat root,
            value := Int.ofNat offset } ∧
        root + subBits ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits.toNat

def validKind (kind : Int) : Prop :=
  kind = LHL.Bench.Clib.Zlib.InflateTable.CODES ∨
    kind = LHL.Bench.Clib.Zlib.InflateTable.LENS ∨
    kind = LHL.Bench.Clib.Zlib.InflateTable.DISTS

def validCodeCount (kind codes : Int) : Prop :=
  (kind = LHL.Bench.Clib.Zlib.InflateTable.CODES → codes = 19) ∧
    (kind = LHL.Bench.Clib.Zlib.InflateTable.LENS → 0 < codes ∧ codes ≤ 288) ∧
    (kind = LHL.Bench.Clib.Zlib.InflateTable.DISTS → 0 < codes ∧ codes ≤ 32)

def requestedRootForKind (kind root : Int) : Prop :=
  (kind = LHL.Bench.Clib.Zlib.InflateTable.CODES → root = 7) ∧
    (kind = LHL.Bench.Clib.Zlib.InflateTable.LENS → root = 9) ∧
    (kind = LHL.Bench.Clib.Zlib.InflateTable.DISTS → root = 5 ∨ root = 6)

def fixedLensWidth (index : Nat) : Int :=
  if index < 144 then 8
  else if index < 256 then 9
  else if index < 280 then 7
  else 8

def LensModeReady (state : Globals) (kind lens codes root : Int) : Prop :=
  kind = LHL.Bench.Clib.Zlib.InflateTable.LENS →
    (root = 9 ∧ 0 < codes ∧ codes ≤ 286) ∨
    (root = 9 ∧ codes = 288 ∧
      ∀ index : Nat, index < 288 →
        PutByte.cell state (lens + Int.ofNat index) = fixedLensWidth index)

def DistsModeReady (state : Globals) (kind lens codes root : Int) : Prop :=
  kind = LHL.Bench.Clib.Zlib.InflateTable.DISTS →
    (root = 6 ∧ 0 < codes ∧ codes ≤ 30) ∨
    (root = 5 ∧ codes = 32 ∧
      ∀ index : Nat, index < 32 →
        PutByte.cell state (lens + Int.ofNat index) = 5)

def AddressInRegion (address base length : Int) : Prop :=
  base ≤ address ∧ address < base + length

def WriteFootprint (before : Globals) (kind codes tablePtr bitsPtr work : Int)
    (address : Int) : Prop :=
  AddressInRegion address work codes ∨
    AddressInRegion address (PutByte.cell before tablePtr)
      (tableCapacity kind * InflateState.codeCells) ∨
    address = tablePtr ∨
    address = bitsPtr ∨
    AddressInRegion address (before.vars "heap_top") 32

def Pre (state : Globals) (kind lens codes tablePtr bitsPtr work : Int) : Prop :=
  validKind kind ∧ codes ≥ 0 ∧ codes < 65536 ∧
    validCodeCount kind codes ∧ 0 ≤ PutByte.cell state bitsPtr ∧
    PutByte.cell state bitsPtr ≤ LHL.Bench.Clib.Zlib.InflateTable.maxBits ∧
    GenBitlen.UserRegion state lens codes ∧ GenBitlen.UserRegion state work codes ∧
    GenBitlen.UserRegion state tablePtr 1 ∧ GenBitlen.UserRegion state bitsPtr 1 ∧
    GenBitlen.UserRegion state (PutByte.cell state tablePtr)
      (tableCapacity kind * InflateState.codeCells) ∧
    StaticMemory.firstFree ≤ lens ∧ StaticMemory.firstFree ≤ work ∧
    StaticMemory.firstFree ≤ tablePtr ∧
    StaticMemory.firstFree ≤ bitsPtr ∧
    StaticMemory.firstFree ≤ PutByte.cell state tablePtr ∧
    GenBitlen.ArenaReady state ∧ state.vars "heap_top" + 32 ≤ state.vars "mem_cap" ∧
    PairwiseDisjoint
      [(lens, codes), (work, codes), (tablePtr, 1), (bitsPtr, 1),
       (PutByte.cell state tablePtr, tableCapacity kind * InflateState.codeCells),
       (state.vars "heap_top", 32)] ∧
    let lengths := (region state lens codes).map Int.toNat
    (∀ value ∈ region state lens codes, 0 ≤ value ∧ value ≤ 15) ∧
    ZlibFormat.validCodeLengths lengths
      (kind != LHL.Bench.Clib.Zlib.InflateTable.CODES) = true ∧
    requestedRootForKind kind (PutByte.cell state bitsPtr) ∧
    LensModeReady state kind lens codes (PutByte.cell state bitsPtr) ∧
    DistsModeReady state kind lens codes (PutByte.cell state bitsPtr) ∧
    (kind = LHL.Bench.Clib.Zlib.InflateTable.CODES →
      ∀ value ∈ region state lens codes, value ≤ 7)

def Success (before final : Globals)
    (kind lens codes tablePtr bitsPtr work : Int) : Prop :=
  let lengths := (region before lens codes).map Int.toNat
  let base := PutByte.cell before tablePtr
  let root := (PutByte.cell final bitsPtr).toNat
  final.vars = before.vars ∧
    final.vars "heap_top" = before.vars "heap_top" ∧
    (memory final).length = (memory before).length ∧
    GenBitlen.ArenaReady final ∧
    (∀ regionBase regionLength,
      RegionValid before regionBase regionLength →
        RegionValid final regionBase regionLength) ∧
    (∀ regionBase regionLength,
      GenBitlen.UserRegion before regionBase regionLength →
        GenBitlen.UserRegion final regionBase regionLength) ∧
    (∀ address,
      ¬ WriteFootprint before kind codes tablePtr bitsPtr work address →
        PutByte.cell final address = PutByte.cell before address) ∧
    RegionValid final base
      (tableCapacity kind * InflateState.codeCells) ∧
    region final lens codes = region before lens codes ∧
    (∀ name ≠ "mem", final.arrs name = before.arrs name) ∧
    PutByte.cell final bitsPtr =
      Int.ofNat (min (PutByte.cell before bitsPtr).toNat
        (ZlibFormat.maxCodeLength lengths)) ∧
    PutByte.cell final tablePtr ≥ base ∧
    (∃ used : Nat,
      PutByte.cell final tablePtr =
        base + Int.ofNat used * InflateState.codeCells ∧
      2 ^ root ≤ used ∧
      Int.ofNat used ≤ tableCapacity kind) ∧
    DecodeTableRep final base root lengths kind ∧
    RootEntryBitsValid final base root ∧
    SubtableEntryBitsValid final base root lengths ∧
    SubtableRegionsValid final base root lengths kind ∧
    RootPrefixProgress final base root lengths ∧
    SubtablePrefixProgress final base root lengths ∧
    SubtableLinksBounded final base root lengths ∧
    ∃ used : Nat,
      PutByte.cell final tablePtr =
        base + Int.ofNat used * InflateState.codeCells ∧
      UsedTableBound final base root lengths used
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateTable
end
