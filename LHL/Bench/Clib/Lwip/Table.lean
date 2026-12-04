-- SPDX-License-Identifier: Apache-2.0
/-
  Contracts of the lwip procedures, as a table: a proof may use it or not.

  Generated from the clib task statements (do not edit).
  Each procedure's contract is the one its own clib task states (or, without
  a task of its own, the one its callers assume).  `specContracts F
  contractTable` is a contract table (`LHL/Logic/Tables.lean`).
-/
import LHL.Bench.Clib.Lwip.Contracts

namespace LHL.Bench.Clib.Lwip.Specs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lwip LHL.Bench.Clib.Lwip.IntermediateSpecs

/-- The contracts of the library's procedures, by procedure name. -/
def contractTable : List (PName × Contract) :=
  [
    (("arena_alloc" : PName), ArenaAlloc.contract),
    (("arena_reset" : PName), ArenaReset.contract),
    (("lwip_htonl" : PName), Htonl.contract),
    (("ip4addr_aton" : PName), Ip4Aton.contract),
    (("ip4addr_ntoa_r" : PName), Ip4Ntoa.contract),
    (("ip6addr_aton" : PName), Ip6Aton.contract),
    (("ip6addr_ntoa_r" : PName), Ip6Ntoa.contract),
    (("memcpy" : PName), Memcpy.contract)
  ]

/-- The library's globals and procedures as one program, for the
    per-procedure tasks: its
    table is the procedures' table, its globals the ones every driver
    declares.  It has no `main`; the drivers add theirs. -/
def library : Program :=
  { ints := LHL.Bench.Clib.Lwip.ints, arrays := LHL.Bench.Clib.Lwip.arrays,
    procs := LHL.Bench.Clib.Lwip.procs, main := "main" }

end LHL.Bench.Clib.Lwip.Specs
