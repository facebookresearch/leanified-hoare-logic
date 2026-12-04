-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lmdb.Code
import LHL.Bench.Clib.Lmdb.Defs.Layout

section
/- Everything `TCB.idListsCorrect` mentions, and nothing else: memory regions,
the lists read from memory, the pure statements about them, the `main`
driver, the function table (the transcription in `LHL.Bench.Clib.Lmdb.Code`) and
the program, for every `MDB_IDL_LOGN` from 0 to 29 (liblmdb's 16 included).

`main` exercises every transcribed function the way liblmdb uses it:

  (a) `A = mdb_midl_alloc(cap_a)`, then `mdb_midl_append(&A, x)` for each of
      the caller's `n` IDs (growing `A` whenever it is full), then
      `mdb_midl_sort(A)`;
  (b) `pos = mdb_midl_search(A, key)`;
  (c) `B = mdb_midl_alloc(cap_b)`, `mdb_midl_append_list(&B, b)` for the
      caller's IDL `b`, `mdb_midl_append_range(&B, lo, cnt)`,
      `mdb_midl_sort(B)`; `M = mdb_midl_alloc(cap_m)`,
      `mdb_midl_append_list(&M, A)`, `mdb_midl_need(&M, B[0])` (the room
      `mdb_midl_xmerge` asks for), `mdb_midl_xmerge(M, B)`; then
      `mdb_midl_shrink(&B)` and `mdb_midl_free(B)`, the end of a free list in
      liblmdb;
  (d) `D`, an ID2L of `p + 1` entries from `malloc`, empty, gets
      `mdb_mid2l_insert(D, &pairs[i])` for each caller pair, each result
      stored in `codes[i]`; `pos2 = mdb_mid2l_search(D, key)`; `S`, another,
      gets `mdb_mid2l_append(S, &pairs[i])`, each result in `codes2[i]`.

Every library call that can fail is checked and clears `ml_ok`; after a
failure the remaining steps are skipped. `MDB_IDL *` arguments point at the
caller's three cells `ml_slots` (the C driver's `MDB_IDL slots[3]`).

The claim: with valid disjoint caller regions, sizes below `2^28`, IDs in
`[0, 2^64)` and an arena large enough for every allocation, `ml_ok = 1` and
  (a) `A` holds a permutation of the input IDs, sorted in decreasing order;
  (b) `pos` is the insertion point of `key` in `A`, pointing at `key` when it
      occurs;
  (c) `M` is sorted in decreasing order and holds the multiset union of the
      input IDs, `b`'s IDs and the range;
  (d) `codes` are `0` for a new ID while the list has room, `-1` for an ID
      already present, `-2` for a new ID once `MDB_IDL_UM_MAX` entries are
      there; `D` holds the accepted pairs, by strictly increasing ID; `pos2`
      is the position of the first ID of `D` not below `key`; `S` holds the
      first `MDB_IDL_UM_MAX` pairs in order, `codes2` being `0` for those and
      `-2` after;
and the input regions are unchanged.
-/

namespace LHL.Bench.Clib.Lmdb.TCB

open LHL LHL.Bench.Clib
/-! ## Memory -/

def memory (state : Globals) : List Int := state.arrs "mem"

def cell (state : Globals) (address : Int) : Int := (memory state).getD address.toNat 0

def region (state : Globals) (base length : Int) : List Int :=
  (memory state).drop base.toNat |>.take length.toNat

def RegionValid (state : Globals) (base length : Int) : Prop :=
  0 ≤ base ∧ 0 ≤ length ∧ base.toNat + length.toNat ≤ (memory state).length

/-- Values of C's 64-bit `size_t`, hence of `MDB_ID`. -/
def FitsSize (value : Int) : Prop :=
  0 ≤ value ∧ value < 18446744073709551616

/-- A count or capacity below `2^28`: no `int` or `unsigned` computation of
the library on the driver's sizes wraps (the largest, `mdb_midl_sort`'s
`l + ir` and `mdb_midl_need`'s rounding, stay below `2^31`). -/
def SizeOk (value : Int) : Prop :=
  0 ≤ value ∧ value < 268435456

def Disjoint (left leftLength right rightLength : Int) : Prop :=
  left + leftLength ≤ right ∨ right + rightLength ≤ left

def PairwiseDisjoint : List (Int × Int) → Prop
  | [] => True
  | (base, length) :: rest =>
      (∀ other ∈ rest, Disjoint base length other.1 other.2) ∧ PairwiseDisjoint rest

/-- A caller-owned region past the null cell and below the arena. -/
def RegionBefore (state : Globals) (arenaBase base length : Int) : Prop :=
  1 ≤ base ∧ RegionValid state base length ∧ base + length ≤ arenaBase

/-- A block in the arena, inside the memory. -/
def HeapRegion (state : Globals) (arenaBase base length : Int) : Prop :=
  arenaBase ≤ base ∧ RegionValid state base length

/-! ## Lists -/

/-- Decreasing order, repetitions allowed: LMDB's IDL order (midl.h:48-53). -/
def SortedDesc (ids : List Int) : Prop := ids.Pairwise (fun x y => y ≤ x)

def StrictlyAscending (ids : List Int) : Prop := ids.Pairwise (· < ·)

/-- The IDs of the IDL at `ids`: `ids[1..ids[0]]`. -/
def idlIds (state : Globals) (ids : Int) : List Int :=
  region state (ids + 1) (cell state ids)

/-- `count` `MDB_ID2` records from `base`, two cells each, as `(mid, mptr)`. -/
def pairsAt (state : Globals) (base : Int) (count : Nat) : List (Int × Int) :=
  (List.range count).map fun (k : Nat) =>
    (cell state (base + 2 * k), cell state (base + 2 * k + 1))

/-- The entries of the ID2L at `ids`: `ids[1..ids[0].mid]`. -/
def id2lEntries (state : Globals) (ids : Int) : List (Int × Int) :=
  pairsAt state (ids + 2) (cell state ids).toNat

/-- The IDs `lo, lo + 1, ..., lo + cnt - 1`, modulo `2^64` like `size_t`. -/
def rangeIds (lo cnt : Int) : List Int :=
  (List.range cnt.toNat).map fun (k : Nat) => (lo + k) % 18446744073709551616

/-- `pos` (counted from 1, as IDL positions) is where `key` belongs in the
decreasing list `ids`: the IDs before it are at least `key`, the IDs from it
on at most `key`, and when `key` occurs, `pos` is one of its positions. When
`key` does not occur, `pos - 1` is the number of IDs above `key`. -/
def InsertionPointDesc (ids : List Int) (key pos : Int) : Prop :=
  1 ≤ pos ∧ pos ≤ ids.length + 1 ∧
    (∀ x ∈ ids.take (pos - 1).toNat, key ≤ x) ∧
    (∀ x ∈ ids.drop (pos - 1).toNat, x ≤ key) ∧
    (key ∈ ids → ids[(pos - 1).toNat]? = some key)

/-- `pos` (counted from 1) is the position of the first ID of the increasing
list `ids` not below `key`, or one past the end. -/
def InsertionPointAsc (ids : List Int) (key pos : Int) : Prop :=
  1 ≤ pos ∧ pos ≤ ids.length + 1 ∧
    (∀ x ∈ ids.take (pos - 1).toNat, x < key) ∧
    (∀ x ∈ ids.drop (pos - 1).toNat, key ≤ x)

/-- Inserting `pairs` one after the other into an ID2L holding `kept`, with
room for `cap` entries: the results (midl.h:169-173: `0` on success, `-1` for
an ID already present; `-2` once the list is full, midl.c:332-334) and the
entries kept, in the order they were accepted. -/
def insertAll (cap : Int) : List (Int × Int) → List (Int × Int) → List Int × List (Int × Int)
  | kept, [] => ([], kept)
  | kept, entry :: rest =>
      if entry.1 ∈ kept.map Prod.fst then
        ((-1) :: (insertAll cap kept rest).1, (insertAll cap kept rest).2)
      else if cap ≤ kept.length then
        ((-2) :: (insertAll cap kept rest).1, (insertAll cap kept rest).2)
      else
        (0 :: (insertAll cap (kept ++ [entry]) rest).1, (insertAll cap (kept ++ [entry]) rest).2)

/-- The results of appending `count` entries to an empty ID2L with room for
`cap` (midl.h:176-181: `0` on success, `-2` if the list is too big). -/
def appendCodes (cap : Int) (count : Nat) : List Int :=
  (List.range count).map fun (k : Nat) => if (k : Int) < cap then 0 else -2

/-! ## The arena -/

/-- The capacity after appending `r` IDs one by one to an IDL of capacity
`cap` holding `count`, and the cells the grows allocate: `mdb_midl_append`
grows a full list by `u` into a block of `cap + u + 2` cells. -/
def appendGrowth (u : Int) : Nat → Int → Int → Int × Int
  | 0, cap, _ => (cap, 0)
  | r + 1, cap, count =>
      if cap ≤ count then
        ((appendGrowth u r (cap + u) (count + 1)).1,
          cap + u + 2 + (appendGrowth u r (cap + u) (count + 1)).2)
      else appendGrowth u r cap (count + 1)

/-- An upper bound on the arena cells `main` takes, `u` being
`MDB_IDL_UM_MAX`:
  * `A`: `cap_a + 2`, and the grows of the `n` appends;
  * `B`: `cap_b + 2`; `mdb_midl_append_list` grows it by `m` when
    `m ≥ cap_b`; `mdb_midl_append_range` grows it by `cnt | u ≤ cnt + u`
    when the range does not fit; `mdb_midl_shrink` reallocates `u + 2`
    cells when the capacity exceeds `u`;
  * `M`: `cap_m + 2`; `mdb_midl_append_list` grows it by `n` when
    `n ≥ cap_m`; `mdb_midl_need` reallocates
    `(t + t/4 + 258) & -256` cells when the `t = n + m + cnt` IDs do not fit;
  * the two ID2Ls, `2 (p + 1)` cells each;
  * `mdb_midl_sort`'s `istack`, 64 cells released on return. -/
def heapCells (logn : Nat) (capA n capB m cnt capM p : Int) : Int :=
  let u := umMax logn
  let capB1 := if capB ≤ m then capB + m else capB
  let capB2 := if capB1 < m + cnt then capB1 + cnt + u else capB1
  let capM1 := if capM ≤ n then capM + n else capM
  let total := n + m + cnt
  (capA + 2 + (appendGrowth u n.toNat capA 0).2) +
    (capB + 2 + (if capB ≤ m then capB1 + 2 else 0) +
      (if capB1 < m + cnt then capB2 + 2 else 0) + (if u < capB2 then u + 2 else 0)) +
    (capM + 2 + (if capM ≤ n then capM1 + 2 else 0) +
      (if capM1 < total then (total + total / 4 + 258) / 256 * 256 else 0)) +
    4 * (p + 1) + ISTACK_CELLS

/-! ## The driver -/

/-! ## The claim -/

def idListsPre (logn : Nat) (state : Globals) : Prop :=
  let arenaBase := state.vars "ml_arena_base"
  let slots := state.vars "ml_slots"
  let a := state.vars "ml_a"
  let n := state.vars "ml_n"
  let b := state.vars "ml_b"
  let m := cell state b
  let cnt := state.vars "ml_cnt"
  let pairs := state.vars "ml_pairs"
  let p := state.vars "ml_p"
  let codes := state.vars "ml_codes"
  let codes2 := state.vars "ml_codes2"
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    SizeOk n ∧ SizeOk m ∧ SizeOk cnt ∧ SizeOk p ∧ SizeOk (state.vars "ml_cap_a") ∧
    SizeOk (state.vars "ml_cap_b") ∧ SizeOk (state.vars "ml_cap_m") ∧
    (∀ x ∈ region state a n, FitsSize x) ∧ (∀ x ∈ idlIds state b, FitsSize x) ∧
    (∀ entry ∈ pairsAt state pairs p.toNat, FitsSize entry.1) ∧
    FitsSize (state.vars "ml_key") ∧ FitsSize (state.vars "ml_lo") ∧
    heapCells logn (state.vars "ml_cap_a") n (state.vars "ml_cap_b") m cnt
      (state.vars "ml_cap_m") p ≤ state.vars "mem_cap" - arenaBase ∧
    RegionBefore state arenaBase slots 3 ∧ RegionBefore state arenaBase a n ∧
    RegionBefore state arenaBase b (m + 1) ∧ RegionBefore state arenaBase pairs (2 * p) ∧
    RegionBefore state arenaBase codes p ∧ RegionBefore state arenaBase codes2 p ∧
    PairwiseDisjoint [(slots, 3), (a, n), (b, m + 1), (pairs, 2 * p), (codes, p), (codes2, p)]

def idListsPost (logn : Nat) (state final : Globals) : Prop :=
  let arenaBase := state.vars "ml_arena_base"
  let a := state.vars "ml_a"
  let n := state.vars "ml_n"
  let b := state.vars "ml_b"
  let m := cell state b
  let lo := state.vars "ml_lo"
  let cnt := state.vars "ml_cnt"
  let key := state.vars "ml_key"
  let pairs := state.vars "ml_pairs"
  let p := state.vars "ml_p"
  let u := umMax logn
  let input := region state a n
  let inserted := insertAll u [] (pairsAt state pairs p.toNat)
  let listA := final.vars "ml_list_a"
  let listM := final.vars "ml_list_m"
  let dirty := final.vars "ml_dirty"
  let seq := final.vars "ml_seq"
  final.vars "ml_ok" = 1 ∧
    -- (a)
    HeapRegion final arenaBase (listA - 1) (n + 2) ∧
    cell final listA = n ∧ n ≤ cell final (listA - 1) ∧
    SortedDesc (idlIds final listA) ∧ (idlIds final listA).Perm input ∧
    -- (b)
    InsertionPointDesc (idlIds final listA) key (final.vars "ml_pos") ∧
    -- (c)
    HeapRegion final arenaBase (listM - 1) (n + m + cnt + 2) ∧
    cell final listM = n + m + cnt ∧ n + m + cnt ≤ cell final (listM - 1) ∧
    SortedDesc (idlIds final listM) ∧
    (idlIds final listM).Perm (input ++ idlIds state b ++ rangeIds lo cnt) ∧
    -- (d)
    region final (state.vars "ml_codes") p = inserted.1 ∧
    HeapRegion final arenaBase dirty (2 * (p + 1)) ∧
    (id2lEntries final dirty).Perm inserted.2 ∧
    StrictlyAscending ((id2lEntries final dirty).map Prod.fst) ∧
    InsertionPointAsc ((id2lEntries final dirty).map Prod.fst) key (final.vars "ml_pos2") ∧
    region final (state.vars "ml_codes2") p = appendCodes u p.toNat ∧
    HeapRegion final arenaBase seq (2 * (p + 1)) ∧
    id2lEntries final seq = (pairsAt state pairs p.toNat).take u.toNat ∧
    -- the inputs
    region final a n = input ∧ region final b (m + 1) = region state b (m + 1) ∧
    region final pairs (2 * p) = region state pairs (2 * p)

/-- LMDB's ID lists, for the configuration `MDB_IDL_LOGN = logn`: with valid
disjoint caller regions and an arena large enough, the driver succeeds; the
appended IDs come out sorted in decreasing order, as a permutation of the
input; the search finds the insertion point; the merge gives the sorted
multiset union; the ID2L functions keep their documented contracts.
Relational and fuel-free. -/
def idLists (logn : Nat) : ProgramSpec where
  pre := idListsPre logn
  post := idListsPost logn

end LHL.Bench.Clib.Lmdb.TCB
end
