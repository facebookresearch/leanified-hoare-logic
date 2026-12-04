-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common

/-!
# Memory vocabulary of the hard C libraries

What a contract says about memory, as
expressions over the entry state. A pointer is an integer cell offset into the
array `mem`, one cell per C object of the element type (`uint8_t`, `uint32_t`,
a structure field), as in `LHL/Bench/Clib/Memory.lean`. A contract states what a
function leaves in memory as one expression over the entry memory
(`writeBlock`, `List.set`), so that frame reasoning is list algebra; -/

namespace LHL.Bench.Clib.Hard

open LHL LHL.Bench.Clib
/-- The cell array every pointer points into. -/
def memory (state : Globals) : List Int := state.arrs "mem"

/-- A memory cell; 0 out of range. -/
def cell (state : Globals) (address : Int) : Int :=
  (memory state).getD address.toNat 0

/-- The `length` cells from `base`. Meant for valid regions (`RegionValid`). -/
def region (state : Globals) (base length : Int) : List Int :=
  ((memory state).drop base.toNat).take length.toNat

/-- `[base, base + length)` lies in `mem`. -/
def RegionValid (state : Globals) (base length : Int) : Prop :=
  0 ≤ base ∧ 0 ≤ length ∧ base.toNat + length.toNat ≤ (memory state).length

/-- The state with `mem` replaced, every scalar and every other array kept. -/
def withMemory (state : Globals) (contents : List Int) : Globals :=
  state.putArr "mem" contents

/-- `cells` written at `base`, the rest of `contents` unchanged. Meant for
blocks that fit (`base + cells.length ≤ contents.length`). -/
def writeBlock (contents : List Int) (base : Int) (cells : List Int) : List Int :=
  contents.take base.toNat ++ cells ++ contents.drop (base.toNat + cells.length)

/-- One cell stored. -/
def setCell (state : Globals) (address value : Int) : Globals :=
  withMemory state ((memory state).set address.toNat value)

/-- Every value is an unsigned `width`-bit value: `0 ≤ v < 2 ^ width`. -/
def Unsigned (width : Nat) (values : List Int) : Prop :=
  ∀ value ∈ values, 0 ≤ value ∧ value < 2 ^ width

/-- Every value is a byte (`uint8_t`). -/
def ByteString (values : List Int) : Prop := Unsigned 8 values

/-- `value` is an unsigned `width`-bit value. -/
def FitsU (width : Nat) (value : Int) : Prop := 0 ≤ value ∧ value < 2 ^ width

/-- `value` is a signed `width`-bit value. -/
def FitsS (width : Nat) (value : Int) : Prop :=
  -2 ^ (width - 1) ≤ value ∧ value < 2 ^ (width - 1)

/-- Two regions do not overlap. -/
def Disjoint (left leftLength right rightLength : Int) : Prop :=
  left + leftLength ≤ right ∨ right + rightLength ≤ left

/-- No two of the regions overlap. -/
def PairwiseDisjoint : List (Int × Int) → Prop
  | [] => True
  | (base, length) :: rest =>
      (∀ other ∈ rest, Disjoint base length other.1 other.2) ∧ PairwiseDisjoint rest

/-- `s` points to a NUL-terminated string of `length` bytes: the `length`
cells from `s` are non-zero as `char`s (`BV.norm 8`), the next one is zero,
all of them in memory. -/
def CString (state : Globals) (s length : Int) : Prop :=
  0 ≤ s ∧ 0 ≤ length ∧ s + length < (memory state).length ∧
    (∀ offset, 0 ≤ offset → offset < length → BV.norm 8 (cell state (s + offset)) ≠ 0) ∧
    BV.norm 8 (cell state (s + length)) = 0

end LHL.Bench.Clib.Hard
