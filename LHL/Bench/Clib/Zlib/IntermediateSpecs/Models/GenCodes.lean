-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BiReverse
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenBitlen
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `gen_codes`: definitions

The definitions filed under `GenCodes` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/GenCodes.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.GenCodes
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def treeCode (state : Globals) (tree node : Int) : Int :=
  PutByte.cell state (GenBitlen.treeAddress tree node 0)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.GenCodes
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.GenCodes
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def nodeCode (state : Globals) (tree node : Int) : Int :=
  BV.norm 16 (GenCodes.treeCode state tree node)

def CodesFitLengths (state : Globals) (tree maxCode : Int) : Prop :=
  ∀ node, 0 ≤ node → node ≤ maxCode →
    let length := GenBitlen.nodeLength state tree node
    length ≠ 0 → nodeCode state tree node < Int.ofNat (2 ^ length)

def PrefixFreeCodes (state : Globals) (tree maxCode : Int) : Prop :=
  ∀ left right, 0 ≤ left → left ≤ maxCode →
    0 ≤ right → right ≤ maxCode → left ≠ right →
    let leftLength := GenBitlen.nodeLength state tree left
    let rightLength := GenBitlen.nodeLength state tree right
    leftLength ≠ 0 → rightLength ≠ 0 →
      if leftLength ≤ rightLength then
        BV.norm leftLength (nodeCode state tree left) ≠
          BV.norm leftLength (nodeCode state tree right)
      else
        BV.norm rightLength (nodeCode state tree left) ≠
          BV.norm rightLength (nodeCode state tree right)
end LHL.Bench.Clib.Zlib.IntermediateSpecs.GenCodes
end

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.GenCodes
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def genNextCodes (base blCount : Int) : Nat -> Int -> Int -> Globals -> Globals
  | 0, _, _, state => state
  | remaining + 1, bits, code, state =>
      let nextCode := BV.binaryTotal 32 .shl
        (BV.binaryTotal 32 .add code
          (BV.norm 16 (PutByte.cell state (blCount + bits - 1)))) 1
      let stored := PutByte.setCell state (base + bits) (BV.norm 16 nextCode)
      genNextCodes base blCount remaining (BV.binaryTotal 32 .add bits 1)
        nextCode stored

def genTreeCodes (base tree : Int) : Nat -> Int -> Globals -> Globals
  | 0, _, state => state
  | remaining + 1, node, state =>
      let length := GenBitlen.treeLength state tree node
      let coded :=
        if BV.relation 16 .eq length 0 then state
        else
          let next := BV.norm 16 (PutByte.cell state (base + length))
          let reversed := BiReverse.value next length
          let withCode := PutByte.setCell state (GenBitlen.treeAddress tree node 0)
            (BV.norm 16 reversed)
          PutByte.setCell withCode (base + length)
            (BV.binaryTotal 16 .add next 1)
      genTreeCodes base tree remaining (BV.binaryTotal 32 .add node 1) coded

def effect (state : Globals) (tree maxCode blCount : Int) : Globals :=
  let arenaMark := state.vars "heap_top"
  let allocated := state.setVar "heap_top" (arenaMark + 16)
  let initialized := PutByte.setCell allocated arenaMark 0
  let nextCodes := genNextCodes arenaMark blCount 15 1 0 initialized
  let codes := genTreeCodes arenaMark tree (maxCode.toNat + 1) 0 nextCodes
  codes.setVar "heap_top" arenaMark

def Ready (state : Globals) (tree maxCode blCount : Int) : Prop :=
  0 <= maxCode ∧ maxCode <= 285 ∧ GenBitlen.ArenaReady state ∧
    state.vars "heap_top" + 16 <= state.vars "mem_cap" ∧
    RegionValid state (state.vars "heap_top") 16 ∧
    RegionValid state blCount 16 ∧
    GenBitlen.UserRegion state tree ((maxCode + 1) * DeflateState.ctDataCells) ∧
    RegionValid state tree ((maxCode + 1) * DeflateState.ctDataCells) ∧
    PairwiseDisjoint
      [(state.vars "heap_top", 16), (blCount, 16),
       (tree, (maxCode + 1) * DeflateState.ctDataCells)] ∧
    GenBitlen.KraftCompatible state tree maxCode blCount

def MayWrite (before : Globals) (tree maxCode address : Int) : Prop :=
  GenBitlen.InRegion address (before.vars "heap_top") 16 ∨
    ∃ node, 0 ≤ node ∧ node ≤ maxCode ∧
      GenBitlen.treeLength before tree node ≠ 0 ∧
      address = GenBitlen.treeAddress tree node 0

def LengthsPreserved
    (before after : Globals) (tree maxCode : Int) : Prop :=
  ∀ node, 0 ≤ node → node ≤ maxCode →
    GenBitlen.treeLength after tree node = GenBitlen.treeLength before tree node

def BlCountPreserved
    (before after : Globals) (blCount : Int) : Prop :=
  region after blCount 16 = region before blCount 16

def Post (before after : Globals) (tree maxCode blCount : Int) : Prop :=
  after = effect before tree maxCode blCount ∧
    GenBitlen.UnchangedOutside before after (MayWrite before tree maxCode) ∧
    GenBitlen.ArenaReady after ∧
    GenBitlen.StaticImagePreserved before after ∧
    LengthsPreserved before after tree maxCode ∧
    BlCountPreserved before after blCount ∧
    GenBitlen.KraftCompatible after tree maxCode blCount ∧
    GenCodes.CodesFitLengths after tree maxCode ∧
    GenCodes.PrefixFreeCodes after tree maxCode
end LHL.Bench.Clib.Zlib.IntermediateSpecs.GenCodes
end
