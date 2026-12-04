-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lmdb.Code
import LHL.Bench.Clib.Lmdb.IntermediateSpecs.Models.Common

/-!
# Contracts of the `MDB_IDL` functions (midl.c:34-279)

One contract per function, `IntermediateSpecs.<F>.spec`, parameterised by
`logn` when the function reads `MDB_IDL_UM_MAX`. Each states, for the calls
the claim makes:

* what the function needs: lists in valid cells (`IdlView`, `IsIdl`,
  `SlotIdl`), sizes that keep every 32-bit `int`/`unsigned` and 64-bit
  `size_t` computation exact, and room in the arena for the blocks it
  allocates (the allocating functions are only specified where they succeed);
* what it does: the result, `heap_top` exactly, the lists it leaves
  (`SlotIdl`/`IsIdl` of the new content, at the new block when it grew), and
  a frame (`SameElsewhere`, `Kept` below the entry `heap_top` outside the cells
  it may write).

A grown list moves to a fresh block at the old `heap_top`; the old block is
left as it was (the frames list it among the written cells all the same,
which callers do not mind: they never read it again).
-/

namespace LHL.Bench.Clib.Lmdb.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lmdb.TCB
namespace MidlSearch

/-- `mdb_midl_search(ids, id)` on a list sorted in decreasing order: the
insertion point of `id` (`InsertionPointDesc`), nothing written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [ids, id] =>
        let xs := idlIds state ids
        IdlView state ids xs ∧ xs.length < INT_LIMIT ∧ SortedDesc xs ∧ FitsSize id
    | _ => False
  post := fun args state result final =>
    match args with
    | [ids, id] => final = state ∧ InsertionPointDesc (idlIds state ids) id result
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end MidlSearch

namespace MidlAlloc

/-- `mdb_midl_alloc(num)` with room for `num + 2` cells: an empty list of
capacity `num` at the old `heap_top` plus one. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [num] => ArenaOk state ∧ 0 ≤ num ∧ num + 2 < INT_LIMIT ∧ Room state (num + 2)
    | _ => False
  post := fun args state result final =>
    match args with
    | [num] =>
        let top := state.vars "heap_top"
        result = top + 1 ∧ ArenaOk final ∧ SameElsewhere state final ∧
          final.vars "heap_top" = top + num + 2 ∧ Kept state final top [] ∧
          IsIdl final (top + 1) num []
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end MidlAlloc

namespace MidlFree

/-- `mdb_midl_free(ids)`: `free` reclaims nothing. -/
def spec : VoidSpec where
  pre := fun args _ => match args with | [_] => True | _ => False
  post := fun args state final =>
    match args with
    | [_] => final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end MidlFree

namespace MidlShrink

/-- `mdb_midl_shrink(idp)` on a block below `heap_top` (its count may exceed
its capacity: only the block is read): a capacity above `MDB_IDL_UM_MAX`
moves the list to a fresh block of `UM_MAX + 2` cells when the arena has room;
nothing below the entry `heap_top` changes but the slot. -/
def spec (logn : Nat) : VoidSpec where
  pre := fun args state =>
    match args with
    | [idp] =>
        let ids := cell state idp
        let cap := cell state (ids - 1)
        logn ≤ 29 ∧ ArenaOk state ∧ RegionValid state idp 1 ∧ idp < state.vars "heap_top" ∧
          2 ≤ ids ∧ 0 ≤ cap ∧ cap < CAP_LIMIT ∧ RegionValid state (ids - 1) (cap + 2) ∧
          ids + cap + 1 ≤ state.vars "heap_top"
    | _ => False
  post := fun args state final =>
    match args with
    | [idp] =>
        let top := state.vars "heap_top"
        let cap := cell state (cell state idp - 1)
        let u := umMax logn
        SameElsewhere state final ∧
          final.vars "heap_top" =
            top + (if u < cap ∧ top + (u + 2) ≤ state.vars "mem_cap" then u + 2 else 0) ∧
          Kept state final top [(idp, 1)]
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract (logn : Nat) : Contract := VoidSpec.toContract (spec logn)
end MidlShrink

namespace MidlGrow

/-- `mdb_midl_grow(idp, num)` (static) with room: the list moved to a fresh
block at the old `heap_top`, `num` cells more capacity, result 0. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [idp, num] =>
        let ids := cell state idp
        let cap := cell state (ids - 1)
        ArenaOk state ∧ SlotIdl state idp ids cap (idlIds state ids) ∧ 0 ≤ num ∧
          num < INT_LIMIT ∧ cap + num < CAP_LIMIT ∧ Room state (cap + num + 2)
    | _ => False
  post := fun args state result final =>
    match args with
    | [idp, num] =>
        let top := state.vars "heap_top"
        let ids := cell state idp
        let cap := cell state (ids - 1)
        result = 0 ∧ ArenaOk final ∧ SameElsewhere state final ∧
          final.vars "heap_top" = top + cap + num + 2 ∧
          SlotIdl final idp (top + 1) (cap + num) (idlIds state ids) ∧
          Kept state final top [(idp, 1)]
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end MidlGrow

namespace MidlNeed

/-- `mdb_midl_need(idp, num)` with room: when the `t = count + num` IDs do not
fit, the list moves to a fresh block of `needSize t` cells (capacity two less,
at least `t`); otherwise nothing changes. Result 0. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [idp, num] =>
        let ids := cell state idp
        let cap := cell state (ids - 1)
        let xs := idlIds state ids
        ArenaOk state ∧ SlotIdl state idp ids cap xs ∧ 0 ≤ num ∧
          xs.length + num < 1073741824 ∧
          (cap < xs.length + num → Room state (needSize (xs.length + num)))
    | _ => False
  post := fun args state result final =>
    match args with
    | [idp, num] =>
        let top := state.vars "heap_top"
        let ids := cell state idp
        let cap := cell state (ids - 1)
        let xs := idlIds state ids
        let t := xs.length + num
        result = 0 ∧
          if cap < t then
            ArenaOk final ∧ SameElsewhere state final ∧
              final.vars "heap_top" = top + needSize t ∧
              SlotIdl final idp (top + 1) (needSize t - 2) xs ∧ Kept state final top [(idp, 1)]
          else final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end MidlNeed

namespace MidlAppend

/-- `mdb_midl_append(idp, id)` with room: `id` appended; a full list
(`cap ≤ count`) first grows by `MDB_IDL_UM_MAX` into a fresh block. -/
def spec (logn : Nat) : ReturnSpec where
  pre := fun args state =>
    match args with
    | [idp, id] =>
        let ids := cell state idp
        let cap := cell state (ids - 1)
        let xs := idlIds state ids
        let u := umMax logn
        logn ≤ 29 ∧ ArenaOk state ∧ SlotIdl state idp ids cap xs ∧ FitsSize id ∧
          (cap ≤ xs.length → cap + u < CAP_LIMIT ∧ Room state (cap + u + 2))
    | _ => False
  post := fun args state result final =>
    match args with
    | [idp, id] =>
        let top := state.vars "heap_top"
        let ids := cell state idp
        let cap := cell state (ids - 1)
        let xs := idlIds state ids
        let u := umMax logn
        let grows := decide (cap ≤ xs.length)
        result = 0 ∧ ArenaOk final ∧ SameElsewhere state final ∧
          final.vars "heap_top" = top + (if grows then cap + u + 2 else 0) ∧
          SlotIdl final idp (if grows then top + 1 else ids) (if grows then cap + u else cap)
            (xs ++ [id]) ∧
          Kept state final top [(idp, 1), (ids - 1, cap + 2)]
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract (logn : Nat) : Contract := ReturnSpec.toContract (spec logn)
end MidlAppend

namespace MidlAppendList

/-- `mdb_midl_append_list(idp, app)` with room: the IDs of `app` (a list
below `heap_top`, apart from the slot and the block) appended; when they do
not fit (`cap ≤ count + app[0]`) the list first grows by `app[0]`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [idp, app] =>
        let ids := cell state idp
        let cap := cell state (ids - 1)
        let xs := idlIds state ids
        let ys := idlIds state app
        ArenaOk state ∧ SlotIdl state idp ids cap xs ∧ IdlView state app ys ∧
          ys.length < INT_LIMIT ∧ app + ys.length + 1 ≤ state.vars "heap_top" ∧
          Disjoint app (ys.length + 1) (ids - 1) (cap + 2) ∧ Disjoint app (ys.length + 1) idp 1 ∧
          (cap ≤ xs.length + ys.length →
            cap + ys.length < CAP_LIMIT ∧ Room state (cap + ys.length + 2))
    | _ => False
  post := fun args state result final =>
    match args with
    | [idp, app] =>
        let top := state.vars "heap_top"
        let ids := cell state idp
        let cap := cell state (ids - 1)
        let xs := idlIds state ids
        let ys := idlIds state app
        let grows := decide (cap ≤ xs.length + ys.length)
        result = 0 ∧ ArenaOk final ∧ SameElsewhere state final ∧
          final.vars "heap_top" = top + (if grows then cap + ys.length + 2 else 0) ∧
          SlotIdl final idp (if grows then top + 1 else ids)
            (if grows then cap + ys.length else cap) (xs ++ ys) ∧
          Kept state final top [(idp, 1), (ids - 1, cap + 2)]
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end MidlAppendList

namespace MidlAppendRange

/-- `mdb_midl_append_range(idp, id, n)` with room: `id + n - 1, ..., id`
(modulo `2^64`) appended; when they do not fit (`cap < count + n`) the list
first grows by `n | MDB_IDL_UM_MAX`. -/
def spec (logn : Nat) : ReturnSpec where
  pre := fun args state =>
    match args with
    | [idp, id, n] =>
        let ids := cell state idp
        let cap := cell state (ids - 1)
        let xs := idlIds state ids
        let g := lorInt n (umMax logn)
        logn ≤ 29 ∧ ArenaOk state ∧ SlotIdl state idp ids cap xs ∧ FitsSize id ∧ 0 ≤ n ∧
          n < INT_LIMIT ∧ (cap < xs.length + n → cap + g < CAP_LIMIT ∧ Room state (cap + g + 2))
    | _ => False
  post := fun args state result final =>
    match args with
    | [idp, id, n] =>
        let top := state.vars "heap_top"
        let ids := cell state idp
        let cap := cell state (ids - 1)
        let xs := idlIds state ids
        let g := lorInt n (umMax logn)
        let grows := decide (cap < xs.length + n)
        result = 0 ∧ ArenaOk final ∧ SameElsewhere state final ∧
          final.vars "heap_top" = top + (if grows then cap + g + 2 else 0) ∧
          SlotIdl final idp (if grows then top + 1 else ids) (if grows then cap + g else cap)
            (xs ++ rangeDesc id n) ∧
          Kept state final top [(idp, 1), (ids - 1, cap + 2)]
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract (logn : Nat) : Contract := ReturnSpec.toContract (spec logn)
end MidlAppendRange

namespace MidlXmerge

/-- `mdb_midl_xmerge(idl, merge)`: two lists sorted in decreasing order, the
destination with room for both, apart: the destination holds their sorted
multiset union; nothing else below `heap_top` changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [idl, merge] =>
        let xs := idlIds state idl
        let ys := idlIds state merge
        let cap := cell state (idl - 1)
        IsIdl state idl cap xs ∧ IdlView state merge ys ∧ SortedDesc xs ∧ SortedDesc ys ∧
          xs.length + ys.length ≤ cap ∧ Disjoint merge (ys.length + 1) (idl - 1) (cap + 2)
    | _ => False
  post := fun args state final =>
    match args with
    | [idl, merge] =>
        let cap := cell state (idl - 1)
        let zs := idlIds final idl
        SameElsewhere state final ∧ final.vars "heap_top" = state.vars "heap_top" ∧
          Kept state final (state.vars "heap_top") [(idl, cap + 1)] ∧
          IsIdl final idl cap zs ∧ SortedDesc zs ∧
          zs.Perm (idlIds state idl ++ idlIds state merge)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end MidlXmerge

namespace MidlSort

/-- `mdb_midl_sort(ids)` on a list below `heap_top`, with room for its
`istack[64]`: the IDs sorted in decreasing order, a permutation of the input;
`heap_top` restored; nothing else below it changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [ids] =>
        let xs := idlIds state ids
        ArenaOk state ∧ IdlView state ids xs ∧ xs.length < 1073741824 ∧
          ids + xs.length + 1 ≤ state.vars "heap_top" ∧ Room state ISTACK_CELLS
    | _ => False
  post := fun args state final =>
    match args with
    | [ids] =>
        let xs := idlIds state ids
        let ys := idlIds final ids
        SameElsewhere state final ∧ final.vars "heap_top" = state.vars "heap_top" ∧
          Kept state final (state.vars "heap_top") [(ids + 1, xs.length)] ∧
          IdlView final ids ys ∧ SortedDesc ys ∧ ys.Perm xs
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end MidlSort

end LHL.Bench.Clib.Lmdb.IntermediateSpecs
