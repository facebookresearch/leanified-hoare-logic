-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lmdb.Code
import LHL.Bench.Clib.Lmdb.TCB

/-!
# Memory vocabulary of the LMDB ID-list contracts

Pure definitions, never the program. * **Frames.** `SameElsewhere state final`: every scalar but `heap_top` and
  every array but `mem` are those of `state`. `Kept state final bound ranges`:
  memory of the same length, the same cells below `bound` outside `ranges`.
  The contracts promise nothing about the cells at or above the entry
  `heap_top` (the free arena, where `mdb_midl_sort` keeps its stack object):
  every object a caller cares about lies below `heap_top`, every block an
  allocation returns lies at or above it.
* **The arena.** `ArenaOk`: `mem_cap` is the length of memory and `heap_top`,
  past the null cell, is inside it; `Room state cells`: `arena_alloc` of
  `cells` succeeds.
* **Lists.** `IdlView` is what `mdb_midl_search`, `mdb_midl_sort` and the
  source lists of `append_list` and `xmerge` read: a count and the IDs after
  it, all of `size_t`. `IsIdl` adds the capacity cell `ids[-1]` of a list
  from `mdb_midl_alloc`, its block `[ids - 1, ids + cap + 1)` and the bound
  `CAP_LIMIT` that keeps every 64-bit sum of the library exact. `SlotIdl` is
  an `MDB_IDL *` argument: a slot below `heap_top`, holding the list, whose
  block lies below `heap_top` too.
-/

namespace LHL.Bench.Clib.Lmdb.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lmdb.TCB
/-- `2^31`: an `int` holds values below it. -/
abbrev INT_LIMIT : Int := 2147483648

/-- `2^62`, a bound on IDL capacities: with it every 64-bit sum the library
forms on a capacity, a count and an `int` stays below `2^64`. -/
abbrev CAP_LIMIT : Int := 4611686018427387904

/-! ## Memory -/

/-- The state with `mem` replaced, every scalar and every other array kept. -/
def withMemory (state : Globals) (contents : List Int) : Globals :=
  state.putArr "mem" contents

/-- `cells` written at `base`, the rest of `contents` unchanged. Meant for
blocks that fit (`base + cells.length ≤ contents.length`). -/
def writeBlock (contents : List Int) (base : Int) (cells : List Int) : List Int :=
  contents.take base.toNat ++ cells ++ contents.drop (base.toNat + cells.length)

/-- The `MDB_ID2` at `address`: `(mid, mptr)`. -/
def entryAt (state : Globals) (address : Int) : Int × Int :=
  (cell state address, cell state (address + 1))

/-! ## Frames -/

/-- `final` is `state` but for `heap_top` and `mem`: every other scalar and
every other array (the result slot included) is kept. -/
def SameElsewhere (state final : Globals) : Prop :=
  final = (state.setVar "heap_top" (final.vars "heap_top")).putArr "mem" (memory final)

/-- `address` lies outside each `(base, length)` range. -/
def Outside (address : Int) (ranges : List (Int × Int)) : Prop :=
  ∀ range ∈ ranges, address < range.1 ∨ range.1 + range.2 ≤ address

/-- Memory of the same length, the same cells below `bound` outside `ranges`. -/
def Kept (state final : Globals) (bound : Int) (ranges : List (Int × Int)) : Prop :=
  (memory final).length = (memory state).length ∧
    ∀ address, 0 ≤ address → address < bound → Outside address ranges →
      cell final address = cell state address

/-! ## The arena -/

/-- `mem_cap` is the length of memory, and `heap_top`, past the null cell, is
inside it. -/
def ArenaOk (state : Globals) : Prop :=
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    1 ≤ state.vars "heap_top" ∧ state.vars "heap_top" ≤ state.vars "mem_cap"

/-- `arena_alloc(cells)` succeeds: the arena has room for `cells` more cells. -/
def Room (state : Globals) (cells : Int) : Prop :=
  state.vars "heap_top" + cells ≤ state.vars "mem_cap"

/-! ## ID lists -/

/-- The list at `ids` holds `xs`: the count `ids[0]`, then the IDs, all of
`size_t`, in valid cells. -/
def IdlView (state : Globals) (ids : Int) (xs : List Int) : Prop :=
  RegionValid state ids (xs.length + 1) ∧ cell state ids = xs.length ∧
    idlIds state ids = xs ∧ ∀ x ∈ xs, FitsSize x

/-- A list from `mdb_midl_alloc` at `ids`, of capacity `cap`, holding `xs`:
the capacity in `ids[-1]`, the block `[ids - 1, ids + cap + 1)` valid and
past the null cell, the count at most the capacity, the capacity below
`CAP_LIMIT`. -/
def IsIdl (state : Globals) (ids cap : Int) (xs : List Int) : Prop :=
  2 ≤ ids ∧ xs.length ≤ cap ∧ cap < CAP_LIMIT ∧ RegionValid state (ids - 1) (cap + 2) ∧
    cell state (ids - 1) = cap ∧ IdlView state ids xs

/-- An `MDB_IDL *idp` argument: the slot `idp`, a valid cell below
`heap_top`, holds `ids`, a list of capacity `cap` holding `xs`, whose block
lies below `heap_top`, apart from the slot. -/
def SlotIdl (state : Globals) (idp ids cap : Int) (xs : List Int) : Prop :=
  RegionValid state idp 1 ∧ idp < state.vars "heap_top" ∧ cell state idp = ids ∧
    IsIdl state ids cap xs ∧ ids + cap + 1 ≤ state.vars "heap_top" ∧
    Disjoint idp 1 (ids - 1) (cap + 2)

/-! ## Arithmetic of the library -/

/-- The IDs `mdb_midl_append_range(idp, id, n)` appends, in position order:
`id + n - 1, ..., id + 1, id`, modulo `2^64`. -/
def rangeDesc (id n : Int) : List Int := (rangeIds id n).reverse

/-- `x | y` on non-negative values (`unsigned` in `append_range`'s growth). -/
def lorInt (x y : Int) : Int := Int.ofNat (x.toNat ||| y.toNat)

/-- The block `mdb_midl_need` reallocates for `t` IDs:
`(t + t/4 + 256 + 2) & -256` cells (a capacity of two cells less). -/
def needSize (t : Int) : Int := (t + t / 4 + 258) / 256 * 256

end LHL.Bench.Clib.Lmdb.IntermediateSpecs
