-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `slide_hash`: definitions

The definitions filed under `SlideHash` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/SlideHash.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.SlideHash
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- Value written for one hash-table entry.  The comparison has the source
`uInt` width and the stored value has the source `Pos` width. -/
def entryValue (wsize entry : Int) : Int :=
  if BV.relation 32 .ule wsize entry then
    BV.binaryTotal 16 .sub entry wsize
  else 0

/-- Exact effect of one translated backwards table scan.  -/
def loopEffect (state : Globals) (pointer wsize : Int) : Nat → Globals
  | 0 => state
  | count + 1 =>
      let nextPointer := pointer - 1
      let entry := BV.norm 16 (PutByte.cell state nextPointer)
      let written := PutByte.setCell state nextPointer (entryValue wsize entry)
      loopEffect written nextPointer wsize count

/-- Memory-safety condition for the same backwards scan.  It follows the
progressively updated state, so it remains meaningful even for overlapping or
otherwise unusual caller layouts. -/
def LoopReady (state : Globals) (pointer wsize : Int) : Nat → Prop
  | 0 => True
  | count + 1 =>
      let nextPointer := pointer - 1
      let entry := BV.norm 16 (PutByte.cell state nextPointer)
      let written := PutByte.setCell state nextPointer (entryValue wsize entry)
      PutByte.ValidRead state nextPointer 1 ∧
        LoopReady written nextPointer wsize count

/-- Caller-visible exact effect of `slide_hash`.  The second table base is
read after the head table has been updated, matching the source execution even
on aliased layouts. -/
def effect (state : Globals) (statePtr : Int) : Globals :=
  let wsize := BV.norm 32 (PutByte.cell state (statePtr + DeflateState.wSize))
  let hashSize := BV.norm 32 (PutByte.cell state (statePtr + DeflateState.hashSize))
  let headPointer :=
    PutByte.cell state (statePtr + DeflateState.head) + hashSize
  let afterHead := loopEffect state headPointer wsize hashSize.toNat
  let previousPointer :=
    PutByte.cell afterHead (statePtr + DeflateState.prev) + wsize
  loopEffect afterHead previousPointer wsize wsize.toNat

def Ready (state : Globals) (statePtr : Int) : Prop :=
  PutByte.ValidRead state (statePtr + DeflateState.wSize) 1 ∧
    PutByte.ValidRead state (statePtr + DeflateState.hashSize) 1 ∧
    PutByte.ValidRead state (statePtr + DeflateState.head) 1 ∧
    let wsize := BV.norm 32 (PutByte.cell state (statePtr + DeflateState.wSize))
    let hashSize := BV.norm 32 (PutByte.cell state (statePtr + DeflateState.hashSize))
    let headPointer :=
      PutByte.cell state (statePtr + DeflateState.head) + hashSize
    let afterHead := loopEffect state headPointer wsize hashSize.toNat
    LoopReady state headPointer wsize hashSize.toNat ∧
      PutByte.ValidRead afterHead (statePtr + DeflateState.prev) 1 ∧
      LoopReady afterHead
        (PutByte.cell afterHead (statePtr + DeflateState.prev) + wsize)
        wsize wsize.toNat
end LHL.Bench.Clib.Zlib.IntermediateSpecs.SlideHash
end
