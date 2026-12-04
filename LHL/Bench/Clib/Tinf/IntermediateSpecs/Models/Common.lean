-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.TCB

/-!
# Memory vocabulary shared by every tinf contract

Cells and blocks of the one `mem` array, read and written as lists, the
caller-owned regions (after the static tables, below the arena), and agreement
below an address, which is how a contract says that only the arena's scratch
cells changed above the caller's data.
-/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
/-- A memory cell; 0 out of range. -/
def cell (contents : List Int) (address : Int) : Int :=
  contents.getD address.toNat 0

/-- `length` cells from `base`: `TCB.region` on a list (`region state = slice (memory state)`). -/
def slice (contents : List Int) (base length : Int) : List Int :=
  (contents.drop base.toNat).take length.toNat

/-- The cell at `address` replaced (no change out of range). -/
def setCell (contents : List Int) (address value : Int) : List Int :=
  contents.set address.toNat value

/-- `cells` written at `base`, the rest of `contents` unchanged. Meant for
blocks that fit (`base + cells.length ≤ contents.length`). -/
def writeBlock (contents : List Int) (base : Int) (cells : List Int) : List Int :=
  contents.take base.toNat ++ cells ++ contents.drop (base.toNat + cells.length)

/-- The state with `mem` replaced, every scalar and every other array kept. -/
def withMemory (state : Globals) (contents : List Int) : Globals :=
  state.putArr "mem" contents

/-- `[base, base + length)` lies in `contents`. -/
def Valid (contents : List Int) (base length : Int) : Prop :=
  0 ≤ base ∧ 0 ≤ length ∧ base.toNat + length.toNat ≤ contents.length

/-- Two memories of the same length that agree on every cell below `bound`. -/
def AgreeBelow (left right : List Int) (bound : Int) : Prop :=
  left.length = right.length ∧
    ∀ address : Nat, (address : Int) < bound → left.getD address 0 = right.getD address 0

/-- The static tables of `Code/StaticMemory.lean` are in place. -/
def StaticTables (contents : List Int) : Prop :=
  contents.take StaticMemory.image.length = StaticMemory.image

/-- A caller-owned block: after the static tables, below the arena's free cells
(`heap_top`), which lie in memory. -/
def Owned (state : Globals) (base length : Int) : Prop :=
  StaticMemory.firstFree ≤ base ∧ 0 ≤ length ∧ base + length ≤ state.vars "heap_top" ∧
    state.vars "heap_top" ≤ (memory state).length

/-- `mem_cap` is the length of `mem`, and the arena (from `heap_top`) has room for
`cells` more cells, as `arena_alloc` checks it. -/
def ArenaRoom (state : Globals) (cells : Int) : Prop :=
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    0 ≤ state.vars "heap_top" ∧ state.vars "heap_top" + cells ≤ state.vars "mem_cap"

/-- The signed value of a 32-bit pattern, what `sint` computes. -/
def sint32 (value : Int) : Int :=
  BV.norm 32 (value + 2147483648) - 2147483648

end LHL.Bench.Clib.Tinf.IntermediateSpecs
