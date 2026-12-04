/-
  SPDX-License-Identifier: BSD-2-Clause

  Opus 1.4 (CELT).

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

namespace LHL.Bench.Clib.Opus

def ec_ilogBody : Cmd :=
  IF (BV.eq 32 (V "_v") 0) ("ret" ::= 0) ("ret" ::= 1) ;;
  (IF (BV.eq 32 (BV.band 32 (V "_v") 4294901760) 0) ("nz" ::= 0) ("nz" ::= 1) ;;
   "m" ::= BV.shl 32 (V "nz") 4 ;;
   "_v" ::= BV.lshr 32 (V "_v") (V "m") ;;
   "ret" ::= BV.bor 32 (V "ret") (V "m")) ;;
  (IF (BV.eq 32 (BV.band 32 (V "_v") 65280) 0) ("nz" ::= 0) ("nz" ::= 1) ;;
   "m" ::= BV.shl 32 (V "nz") 3 ;;
   "_v" ::= BV.lshr 32 (V "_v") (V "m") ;;
   "ret" ::= BV.bor 32 (V "ret") (V "m")) ;;
  (IF (BV.eq 32 (BV.band 32 (V "_v") 240) 0) ("nz" ::= 0) ("nz" ::= 1) ;;
   "m" ::= BV.shl 32 (V "nz") 2 ;;
   "_v" ::= BV.lshr 32 (V "_v") (V "m") ;;
   "ret" ::= BV.bor 32 (V "ret") (V "m")) ;;
  (IF (BV.eq 32 (BV.band 32 (V "_v") 12) 0) ("nz" ::= 0) ("nz" ::= 1) ;;
   "m" ::= BV.shl 32 (V "nz") 1 ;;
   "_v" ::= BV.lshr 32 (V "_v") (V "m") ;;
   "ret" ::= BV.bor 32 (V "ret") (V "m")) ;;
  IF (BV.eq 32 (BV.band 32 (V "_v") 2) 0) ("nz" ::= 0) ("nz" ::= 1) ;;
  "ret" ::= BV.add 32 (V "ret") (V "nz") ;;
  RETURN (V "ret")

/-- entcode.c:41-62. The number of significant bits of `_v` (0 for 0). -/
def ec_ilog : Proc :=
  proc ["_v"] ["ret", "m", "nz"] ec_ilogBody

def isqrt32Body : Cmd :=
  "g" ::= BV.lit 32 0 ;;
  "r" ::= CALL "ec_ilog" [V "_val"] ;;
  "bshift" ::= BV.ashr 32 (BV.sub 32 (V "r") 1) 1 ;;
  "b" ::= BV.shl 32 1 (V "bshift") ;;
  WHILE (BV.sle 32 0 (V "bshift")) (
    "t" ::= BV.shl 32 (BV.add 32 (BV.shl 32 (V "g") 1) (V "b")) (V "bshift") ;;
    WHEN (BV.ule 32 (V "t") (V "_val")) (
      "g" ::= BV.add 32 (V "g") (V "b") ;;
      "_val" ::= BV.sub 32 (V "_val") (V "t")) ;;
    "b" ::= BV.lshr 32 (V "b") 1 ;;
    "bshift" ::= BV.sub 32 (V "bshift") 1) ;;
  RETURN (V "g")

/-- mathops.c:43-66. `floor(sqrt(_val))` for `_val > 0`, digit by digit. -/
def isqrt32 : Proc :=
  proc ["_val"] ["b", "g", "bshift", "t", "r"] isqrt32Body

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("ec_ilog", ec_ilog),
  ("isqrt32", isqrt32)]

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

end LHL.Bench.Clib.Opus
