/-
  SPDX-License-Identifier: MIT

  UCSC Genome Browser kent source (v505).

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
import LHL.Bench.Clib.Memory

namespace LHL.Bench.Clib.Kent

def countSameAsStartBody : Cmd :=
  "v" ::= A "mem" (V "s") ;;
  WHEN (BV.slt 32 127 (V "max")) ("max" ::= BV.lit 32 127) ;;
  "i" ::= BV.lit 32 1 ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0 &&? BV.slt 32 (V "i") (V "max")) (
    IF (A "mem" (V "s" + V "i") !=? V "v") ("go" ::= 0) ("i" ::= BV.add 32 (V "i") 1)) ;;
  RETURN (V "i")

/-- rle.c:10-21. The number of bytes from `s`, at most `max` and at most 127, equal to the first; at least 1. -/
def countSameAsStart : Proc :=
  proc ["s", "max"] ["v", "i", "go"] countSameAsStartBody

def rleCompressBody : Cmd :=
  "in" ::= V "vIn" ;;
  "endIn" ::= V "in" + V "inSize" ;;
  "s" ::= V "in" ;;
  "d" ::= V "out" ;;
  "uncStart" ::= V "in" ;;
  WHILE (V "endIn" - V "s" !=? 0) (
    "sizeLeft" ::= V "endIn" - V "s" ;;
    "sameCount" ::= CALL "countSameAsStart" [V "s", V "sizeLeft"] ;;
    "uncSize" ::= V "s" - V "uncStart" ;;
    IF (BV.sle 32 3 (V "sameCount")) (
      "uncSize" ::= V "s" - V "uncStart" ;;
      WHILE (BV.slt 32 0 (V "uncSize")) (
        "size" ::= V "uncSize" ;;
        WHEN (BV.slt 32 127 (V "size")) ("size" ::= BV.lit 32 127) ;;
        "mem"⟦V "d"⟧ ::= BV.cast 8 (V "size") ;;
        "d" ::= V "d" + 1 ;;
        CALL "memcpy" [V "d", V "uncStart", V "size"] ;;
        "d" ::= V "d" + V "size" ;;
        "uncSize" ::= BV.sub 32 (V "uncSize") (V "size") ;;
        "uncStart" ::= V "uncStart" + V "size") ;;
      "mem"⟦V "d"⟧ ::= BV.cast 8 (BV.neg 32 (V "sameCount")) ;;
      "d" ::= V "d" + 1 ;;
      "mem"⟦V "d"⟧ ::= A "mem" (V "s") ;;
      "d" ::= V "d" + 1 ;;
      "s" ::= V "s" + V "sameCount" ;;
      "uncStart" ::= V "s") (
      "s" ::= V "s" + V "sameCount")) ;;
  "uncSize" ::= V "s" - V "uncStart" ;;
  WHILE (BV.slt 32 0 (V "uncSize")) (
    "size" ::= V "uncSize" ;;
    WHEN (BV.slt 32 127 (V "size")) ("size" ::= BV.lit 32 127) ;;
    "mem"⟦V "d"⟧ ::= BV.cast 8 (V "size") ;;
    "d" ::= V "d" + 1 ;;
    CALL "memcpy" [V "d", V "uncStart", V "size"] ;;
    "d" ::= V "d" + V "size" ;;
    "uncSize" ::= BV.sub 32 (V "uncSize") (V "size") ;;
    "uncStart" ::= V "uncStart" + V "size") ;;
  RETURN (V "d" - V "out")

/-- rle.c:23-71. Run-length encodes the `inSize` bytes at `vIn` into `out` and returns the encoded size. -/
def rleCompress : Proc :=
  proc ["vIn", "inSize", "out"] ["in", "endIn", "s", "d", "uncStart", "uncSize", "sameCount", "sizeLeft", "size"] rleCompressBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("memcpy", Memory.memcpy),
  ("countSameAsStart", countSameAsStart),
  ("rleCompress", rleCompress)]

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

end LHL.Bench.Clib.Kent
