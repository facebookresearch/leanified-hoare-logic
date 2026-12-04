-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sodium.Code
import LHL.Bench.Clib.Sodium.Format

/-!
# Memory vocabulary shared by the codecs' contracts

Cells, blocks written at once, a NUL-terminated string, the `size_t` range,
and the arena's room. The contracts say what a function leaves in memory as
one expression over the entry memory (`writeBlock`, `List.set`), so that a
caller's frame reasoning is list algebra.
-/

namespace LHL.Bench.Clib.Sodium.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Sodium.TCB
/-- A memory cell; 0 out of range. -/
def cell (state : Globals) (address : Int) : Int :=
  (memory state).getD address.toNat 0

/-- The state with `mem` replaced, every scalar and every other array kept. -/
def withMemory (state : Globals) (contents : List Int) : Globals :=
  state.putArr "mem" contents

/-- One cell stored. -/
def setCell (state : Globals) (address value : Int) : Globals :=
  withMemory state ((memory state).set address.toNat value)

/-- `cells` written at `base`, the rest of `contents` unchanged. Meant for
blocks that fit (`base + cells.length ≤ contents.length`). -/
def writeBlock (contents : List Int) (base : Int) (cells : List Int) : List Int :=
  contents.take base.toNat ++ cells ++ contents.drop (base.toNat + cells.length)

/-- A value of `size_t` (LP64). -/
def FitsSize (value : Int) : Prop := 0 ≤ value ∧ value < 2 ^ 64

/-- `s` points to a NUL-terminated string of `length` bytes: the `length`
cells from `s` are non-zero as `char`s (`BV.norm 8`, the code's
`BV.eq 8 _ 0`), the next one is zero, all of them in memory. -/
def CString (state : Globals) (s length : Int) : Prop :=
  0 ≤ s ∧ 0 ≤ length ∧ s + length < (memory state).length ∧
    (∀ offset, 0 ≤ offset → offset < length → BV.norm 8 (cell state (s + offset)) ≠ 0) ∧
    BV.norm 8 (cell state (s + length)) = 0

/-- `mem_cap` is the length of `mem`, and the arena (from `heap_top`) has room
for `cells` more cells, as `arena_alloc` checks it. -/
def ArenaRoom (state : Globals) (cells : Int) : Prop :=
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    0 ≤ state.vars "heap_top" ∧ state.vars "heap_top" + cells ≤ state.vars "mem_cap"

end LHL.Bench.Clib.Sodium.IntermediateSpecs
