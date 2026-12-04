/-
  SPDX-License-Identifier: MIT

  libdivsufsort (2.0.1).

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

namespace LHL.Bench.Clib.Libdivsufsort

def binarysearch_lowerBody : Cmd :=
  "i" ::= BV.lit 32 0 ;;
  "half" ::= BV.ashr 32 (V "size") 1 ;;
  WHILE (BV.slt 32 0 (V "size")) (
    WHEN (BV.slt 32 (A "mem" (V "A" + (V "i" + V "half"))) (V "value")) (
      "i" ::= BV.add 32 (BV.add 32 (V "i") (V "half")) 1 ;;
      "half" ::= BV.sub 32 (V "half") (BV.xor 32 (BV.band 32 (V "size") 1) 1)) ;;
    "size" ::= V "half" ;;
    "half" ::= BV.ashr 32 (V "half") 1) ;;
  RETURN (V "i")

/-- utils.c:33-46. The number of elements of the sorted `A[0 .. size)` that are below `value`. -/
def binarysearch_lower : Proc :=
  proc ["A", "size", "value"] ["half", "i"] binarysearch_lowerBody

def tr_fixdownBody : Cmd :=
  "v" ::= A "mem" (V "SA" + V "i") ;;
  "c" ::= A "mem" (V "ISAd" + V "v") ;;
  "j" ::= BV.add 32 (BV.mul 32 2 (V "i")) 1 ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0 &&? BV.slt 32 (V "j") (V "size")) (
    "k" ::= V "j" ;;
    "j" ::= BV.add 32 (V "j") 1 ;;
    "d" ::= A "mem" (V "ISAd" + A "mem" (V "SA" + V "k")) ;;
    "e" ::= A "mem" (V "ISAd" + A "mem" (V "SA" + V "j")) ;;
    WHEN (BV.slt 32 (V "d") (V "e")) (
      "k" ::= V "j" ;;
      "d" ::= V "e") ;;
    IF (BV.sle 32 (V "d") (V "c")) (
      "go" ::= 0) (
      "mem"⟦V "SA" + V "i"⟧ ::= A "mem" (V "SA" + V "k") ;;
      "i" ::= V "k" ;;
      "j" ::= BV.add 32 (BV.mul 32 2 (V "i")) 1)) ;;
  "mem"⟦V "SA" + V "i"⟧ ::= V "v"

/-- trsort.c:96-109. Sift `SA[i]` down the max-heap `SA` ordered by the key `ISAd[SA[x]]`, moving the hole instead of swapping. -/
def tr_fixdown : Proc :=
  proc ["ISAd", "SA", "i", "size"] ["j", "k", "v", "c", "d", "e", "go"] tr_fixdownBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("binarysearch_lower", binarysearch_lower),
  ("tr_fixdown", tr_fixdown)]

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

end LHL.Bench.Clib.Libdivsufsort
