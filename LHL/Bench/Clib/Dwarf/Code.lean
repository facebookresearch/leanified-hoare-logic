/-
  SPDX-License-Identifier: BSD-2-Clause

  elftoolchain libdwarf (r3286, FreeBSD contrib).

  The transcribed C functions as LHL procedures.

  Generated benchmark module (do not edit).  Imports only `LHL.Core`,
  `LHL.Notation` and the shared C library procedures
  (`LHL.Bench.Clib.Memory`); well-formedness is checked in `Wf.lean`, the
  contracts are `Contracts.lean`.  The upstream licence and copyright
  notices: `NOTICE` (clib).

  No driver: each function is a task of its own.  Memory is the array
  `mem` of `mem_cap` cells; a pointer is a cell offset, one cell per C
  object of the element type (`uint8_t`, `uint32_t`, a structure field),
  cell zero is null, and C widths are explicit bit-vector operations.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Clib.Dwarf

def «_dwarf_write_sleb128Body» : Cmd :=
  "p" ::= V "data" ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0) (
    WHEN (V "end" <=? V "p") (RETURN (-1)) ;;
    "mem"⟦V "p"⟧ ::= BV.cast 8 (BV.band 64 (V "val") 127) ;;
    "val" ::= BV.ashr 64 (V "val") 7 ;;
    IF (BV.eq 64 (V "val") 0 &&? BV.eq 32 (BV.band 32 (A "mem" (V "p")) 64) 0 ||? BV.eq 64 (V "val") (BV.lit 64 (-1)) &&? !? (BV.eq 32 (BV.band 32 (A "mem" (V "p")) 64) 0)) (
      "p" ::= V "p" + 1 ;;
      "go" ::= 0) (
      "mem"⟦V "p"⟧ ::= BV.cast 8 (BV.bor 32 (A "mem" (V "p")) 128) ;;
      "p" ::= V "p" + 1)) ;;
  RETURN (V "p" - V "data")

/-- libdwarf_rw.c:298-319. The signed LEB128 encoding of `val` into `[data, end)`: its length, or -1 when it does not fit. -/
def «_dwarf_write_sleb128» : Proc :=
  proc ["data", "end", "val"] ["p", "go"] «_dwarf_write_sleb128Body»

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("_dwarf_write_sleb128", «_dwarf_write_sleb128»)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

/-- The library's globals and procedures, for well-formedness (`Wf.lean`): the
library has no driver, so there is no `main`. -/
def library : Program where
  ints := ints
  arrays := arrays
  procs := procs
  main := "main"

end LHL.Bench.Clib.Dwarf
