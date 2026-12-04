-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwip.Code
import LHL.Bench.Clib.Lwip.TCB

/-!
# Memory vocabulary shared by every lwIP contract

Cells, blocks written at once, agreement below an address (how a contract says
that only the arena's scratch cells changed above the caller's data), the
arena's room, the C string at a pointer, and the character classes of
`Code/Layout.lean` as Boolean functions on a cell.
-/

namespace LHL.Bench.Clib.Lwip.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lwip.TCB
/-- A memory cell; 0 out of range. -/
def cell (state : Globals) (address : Int) : Int :=
  (memory state).getD address.toNat 0

/-- The state with `mem` replaced, every scalar and every other array kept. -/
def withMemory (state : Globals) (contents : List Int) : Globals :=
  state.putArr "mem" contents

/-- `cells` written at `base`, the rest of `contents` unchanged. Meant for
blocks that fit (`base + cells.length ≤ contents.length`). -/
def writeBlock (contents : List Int) (base : Int) (cells : List Int) : List Int :=
  contents.take base.toNat ++ cells ++ contents.drop (base.toNat + cells.length)

/-- Two memories of the same length that agree on every cell below `bound`. -/
def AgreeBelow (left right : List Int) (bound : Int) : Prop :=
  left.length = right.length ∧
    ∀ address : Nat, (address : Int) < bound → left.getD address 0 = right.getD address 0

/-- `mem_cap` is the length of `mem`, and the arena (from `heap_top`) has room
for `cells` more cells, as `arena_alloc` checks it. -/
def ArenaRoom (state : Globals) (cells : Int) : Prop :=
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    0 ≤ state.vars "heap_top" ∧ state.vars "heap_top" + cells ≤ state.vars "mem_cap"

/-- `[base, base + length)` lies below `heap_top`, away from the stack objects
a callee allocates. -/
def BelowArena (state : Globals) (base length : Int) : Prop :=
  0 ≤ base ∧ 0 ≤ length ∧ base + length ≤ state.vars "heap_top"

/-- Values of C's `size_t`. -/
def FitsSize (value : Int) : Prop :=
  0 ≤ value ∧ value < 18446744073709551616

/-! ## C strings -/

/-- The characters of the C string at `p`, up to its NUL (excluded). -/
def textAt (state : Globals) (p : Int) : List Int :=
  ((memory state).drop p.toNat).takeWhile (· ≠ 0)

/-! ## Character classes (`Code/Layout.lean`), on the value of a cell -/

/-- `lwip_in_range(c, lo, up)`: the `u8_t` reading of `c` lies in `[lo, up]`. -/
def inRangeB (c lo hi : Int) : Bool :=
  decide (lo ≤ BV.norm 8 c) && decide (BV.norm 8 c ≤ hi)

/-- `lwip_isdigit(c)`. -/
def isDigitB (c : Int) : Bool := inRangeB c 48 57

/-- `lwip_isxdigit(c)`. -/
def isXDigitB (c : Int) : Bool := isDigitB c || inRangeB c 97 102 || inRangeB c 65 70

/-- `lwip_islower(c)`. -/
def isLowerB (c : Int) : Bool := inRangeB c 97 122

/-- `lwip_isspace(c)`, on the cell itself (no `u8_t` cast). -/
def isSpaceB (c : Int) : Bool :=
  decide (c = 32) || decide (c = 12) || decide (c = 10) || decide (c = 13) ||
    decide (c = 9) || decide (c = 11)

end LHL.Bench.Clib.Lwip.IntermediateSpecs
