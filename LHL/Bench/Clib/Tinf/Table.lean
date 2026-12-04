-- SPDX-License-Identifier: Apache-2.0
/-
  Contracts of the tinf procedures, as a table: a proof may use it or not.

  Generated from the clib task statements (do not edit).
  Each procedure's contract is the one its own clib task states (or, without
  a task of its own, the one its callers assume).  `specContracts F
  contractTable` is a contract table (`LHL/Logic/Tables.lean`).
-/
import LHL.Bench.Clib.Tinf.Contracts

namespace LHL.Bench.Clib.Tinf.Specs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf LHL.Bench.Clib.Tinf.TCB LHL.Bench.Clib.Tinf.IntermediateSpecs
open LHL.Bench.Clib.Zlib

/-- The contracts of the library's procedures, by procedure name. -/
def contractTable : List (PName × Contract) :=
  [
    (("arena_alloc" : PName), ArenaAlloc.contract),
    (("arena_reset" : PName), ArenaReset.contract),
    (("tinf_build_fixed_trees" : PName), BuildFixedTrees.contract),
    (("tinf_build_tree" : PName), BuildTree.contract),
    (("tinf_decode_symbol" : PName), DecodeSymbol.contract),
    (("tinf_decode_trees" : PName), DecodeTrees.contract),
    (("tinf_getbits" : PName), Getbits.contract),
    (("tinf_getbits_base" : PName), GetbitsBase.contract),
    (("tinf_getbits_no_refill" : PName), GetbitsNoRefill.contract),
    (("tinf_inflate_block_data" : PName), InflateBlockData.contract),
    (("tinf_inflate_dynamic_block" : PName), InflateDynamicBlock.contract),
    (("tinf_inflate_fixed_block" : PName), InflateFixedBlock.contract),
    (("tinf_inflate_uncompressed_block" : PName), InflateUncompressedBlock.contract),
    (("read_be32" : PName), ReadBe32.contract),
    (("read_le16" : PName), ReadLe16.contract),
    (("tinf_refill" : PName), Refill.contract),
    (("tinf_adler32" : PName), TinfAdler32.contract),
    (("tinf_uncompress" : PName), Uncompress.contract),
    (("tinf_zlib_uncompress" : PName), ZlibUncompress.contract)
  ]

/-- The library's globals and procedures as one program, for the
    per-procedure tasks: its
    table is the procedures' table, its globals the ones every driver
    declares.  It has no `main`; the drivers add theirs. -/
def library : Program :=
  { ints := LHL.Bench.Clib.Tinf.ints, arrays := LHL.Bench.Clib.Tinf.arrays,
    procs := LHL.Bench.Clib.Tinf.procs, main := "main" }

end LHL.Bench.Clib.Tinf.Specs
