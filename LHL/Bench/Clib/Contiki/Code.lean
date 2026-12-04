/-
  SPDX-License-Identifier: BSD-3-Clause

  Contiki OS (3.x, uIP).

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

namespace LHL.Bench.Clib.Contiki

def chksumBody : Cmd :=
  "dataptr" ::= V "data" ;;
  "last_byte" ::= V "data" + V "len" - 1 ;;
  WHILE (V "dataptr" <? V "last_byte") (
    "t" ::= BV.cast 16 (BV.add 32 (BV.shl 32 (A "mem" (V "dataptr")) 8) (A "mem" (V "dataptr" + 1))) ;;
    "sum" ::= BV.add 16 (V "sum") (V "t") ;;
    WHEN (BV.ult 16 (V "sum") (V "t")) ("sum" ::= BV.add 16 (V "sum") 1) ;;
    "dataptr" ::= V "dataptr" + 2) ;;
  WHEN (V "dataptr" ==? V "last_byte") (
    "t" ::= BV.cast 16 (BV.add 32 (BV.shl 32 (A "mem" (V "dataptr")) 8) 0) ;;
    "sum" ::= BV.add 16 (V "sum") (V "t") ;;
    WHEN (BV.ult 16 (V "sum") (V "t")) ("sum" ::= BV.add 16 (V "sum") 1)) ;;
  RETURN (V "sum")

/-- uip.c:263-292. The 16-bit ones'-complement sum of `sum` and the big-endian 16-bit words of `[data, data + len)`, an odd last byte padded with a zero byte. -/
def chksum : Proc :=
  proc ["sum", "data", "len"] ["t", "dataptr", "last_byte"] chksumBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("chksum", chksum)]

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

end LHL.Bench.Clib.Contiki
