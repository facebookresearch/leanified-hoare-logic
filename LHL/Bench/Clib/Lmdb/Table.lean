-- SPDX-License-Identifier: Apache-2.0
/-
  Contracts of the lmdb procedures, as a table: a proof may use it or not.

  Generated from the clib task statements (do not edit).
  Each procedure's contract is the one its own clib task states (or, without
  a task of its own, the one its callers assume).  `specContracts F
  contractTable` is a contract table (`LHL/Logic/Tables.lean`).
-/
import LHL.Bench.Clib.Lmdb.Contracts

namespace LHL.Bench.Clib.Lmdb.Specs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lmdb

/-- The contracts of the library's procedures, by procedure name. -/
def contractTable (logn : Nat) : List (PName × Contract) :=
  [
    (("arena_alloc" : PName), IntermediateSpecs.ArenaAlloc.contract),
    (("arena_reset" : PName), IntermediateSpecs.ArenaReset.contract),
    (("cellcpy" : PName), IntermediateSpecs.Cellcpy.contract),
    (("free" : PName), IntermediateSpecs.Free.contract),
    (("malloc" : PName), IntermediateSpecs.Malloc.contract),
    (("mdb_mid2l_append" : PName), (IntermediateSpecs.Mid2lAppend.contract logn)),
    (("mdb_mid2l_insert" : PName), (IntermediateSpecs.Mid2lInsert.contract logn)),
    (("mdb_mid2l_search" : PName), IntermediateSpecs.Mid2lSearch.contract),
    (("mdb_midl_alloc" : PName), IntermediateSpecs.MidlAlloc.contract),
    (("mdb_midl_append" : PName), (IntermediateSpecs.MidlAppend.contract logn)),
    (("mdb_midl_append_list" : PName), IntermediateSpecs.MidlAppendList.contract),
    (("mdb_midl_append_range" : PName), (IntermediateSpecs.MidlAppendRange.contract logn)),
    (("mdb_midl_free" : PName), IntermediateSpecs.MidlFree.contract),
    (("mdb_midl_grow" : PName), IntermediateSpecs.MidlGrow.contract),
    (("mdb_midl_need" : PName), IntermediateSpecs.MidlNeed.contract),
    (("mdb_midl_search" : PName), IntermediateSpecs.MidlSearch.contract),
    (("mdb_midl_shrink" : PName), (IntermediateSpecs.MidlShrink.contract logn)),
    (("mdb_midl_sort" : PName), IntermediateSpecs.MidlSort.contract),
    (("mdb_midl_xmerge" : PName), IntermediateSpecs.MidlXmerge.contract),
    (("realloc_sized" : PName), IntermediateSpecs.ReallocSized.contract)
  ]

/-- The library's globals and procedures as one program, for the
    per-procedure tasks: its
    table is the procedures' table, its globals the ones every driver
    declares.  It has no `main`; the drivers add theirs. -/
def library (logn : Nat) : Program :=
  { ints := LHL.Bench.Clib.Lmdb.ints, arrays := LHL.Bench.Clib.Lmdb.arrays,
    procs := LHL.Bench.Clib.Lmdb.procs logn, main := "main" }

end LHL.Bench.Clib.Lmdb.Specs
