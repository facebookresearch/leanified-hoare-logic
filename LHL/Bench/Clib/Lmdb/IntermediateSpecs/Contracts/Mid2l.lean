-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lmdb.Code
import LHL.Bench.Clib.Lmdb.IntermediateSpecs.Models.Common

/-!
# Contracts of the `MDB_ID2L` functions (midl.c:281-356)

An ID2L at `ids` has its count in the cell `ids` (element 0's `mid`) and its
entries, two cells each, from `ids + 2` (`id2lEntries`). The callers give the
list room for one more entry than it holds (`2 * (count + 2)` valid cells), and
the new entry at `id` lies apart from those cells.
-/

namespace LHL.Bench.Clib.Lmdb.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lmdb.TCB
namespace Mid2lSearch

/-- `mdb_mid2l_search(ids, id)` on a list sorted by strictly increasing `mid`:
the position of the first `mid` not below `id` (`InsertionPointAsc`), nothing
written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [ids, id] =>
        let count := cell state ids
        let es := id2lEntries state ids
        0 ≤ count ∧ count < INT_LIMIT ∧ RegionValid state ids (2 * (count + 1)) ∧
          StrictlyAscending (es.map Prod.fst) ∧ (∀ e ∈ es, FitsSize e.1) ∧ FitsSize id
    | _ => False
  post := fun args state result final =>
    match args with
    | [ids, id] =>
        final = state ∧ InsertionPointAsc ((id2lEntries state ids).map Prod.fst) id result
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Mid2lSearch

namespace Mid2lInsert

/-- `mdb_mid2l_insert(ids, id)`: `-1` and nothing changed when `id->mid` is
present, `-2` and nothing changed when the list holds `MDB_IDL_UM_MAX`
entries, otherwise `0` and the entry inserted: the list stays strictly
increasing and holds the old entries and the new one. -/
def spec (logn : Nat) : ReturnSpec where
  pre := fun args state =>
    match args with
    | [ids, id] =>
        let count := cell state ids
        let es := id2lEntries state ids
        logn ≤ 29 ∧ 0 ≤ count ∧ count < 268435456 ∧ RegionValid state ids (2 * (count + 2)) ∧
          StrictlyAscending (es.map Prod.fst) ∧ (∀ e ∈ es, FitsSize e.1) ∧
          RegionValid state id 2 ∧ Disjoint id 2 ids (2 * (count + 2)) ∧ FitsSize (cell state id)
    | _ => False
  post := fun args state result final =>
    match args with
    | [ids, id] =>
        let count := cell state ids
        let es := id2lEntries state ids
        let entry := entryAt state id
        if entry.1 ∈ es.map Prod.fst then result = MID2L_DUPLICATE ∧ final = state
        else if umMax logn ≤ count then result = MID2L_TOO_BIG ∧ final = state
        else
          result = MID2L_OK ∧ SameElsewhere state final ∧
            final.vars "heap_top" = state.vars "heap_top" ∧
            Kept state final (state.vars "heap_top") [(ids, 2 * (count + 2))] ∧
            cell final ids = count + 1 ∧
            StrictlyAscending ((id2lEntries final ids).map Prod.fst) ∧
            (id2lEntries final ids).Perm (es ++ [entry])
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract (logn : Nat) : Contract := ReturnSpec.toContract (spec logn)
end Mid2lInsert

namespace Mid2lAppend

/-- `mdb_mid2l_append(ids, id)`: `-2` and nothing changed when the list holds
`MDB_IDL_UM_MAX` entries, otherwise `0` and the entry appended. -/
def spec (logn : Nat) : ReturnSpec where
  pre := fun args state =>
    match args with
    | [ids, id] =>
        let count := cell state ids
        logn ≤ 29 ∧ 0 ≤ count ∧ count < CAP_LIMIT ∧ RegionValid state ids (2 * (count + 2)) ∧
          RegionValid state id 2 ∧ Disjoint id 2 ids (2 * (count + 2))
    | _ => False
  post := fun args state result final =>
    match args with
    | [ids, id] =>
        let count := cell state ids
        if umMax logn ≤ count then result = MID2L_TOO_BIG ∧ final = state
        else
          result = MID2L_OK ∧ SameElsewhere state final ∧
            final.vars "heap_top" = state.vars "heap_top" ∧
            Kept state final (state.vars "heap_top") [(ids, 2 * (count + 2))] ∧
            cell final ids = count + 1 ∧
            id2lEntries final ids = id2lEntries state ids ++ [entryAt state id]
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract (logn : Nat) : Contract := ReturnSpec.toContract (spec logn)
end Mid2lAppend

end LHL.Bench.Clib.Lmdb.IntermediateSpecs
