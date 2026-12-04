/-
  SPDX-License-Identifier: MIT

  swenson/sort (sort.h, 2024).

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

namespace LHL.Bench.Clib.Swensonsort

def shell_sortBody : Cmd :=
  "inci" ::= 47 ;;
  "inc" ::= A "shell_gaps" (V "inci") ;;
  WHEN (BV.ule 64 (V "size") 1) RET ;;
  WHILE (BV.ult 64 (BV.lshr 64 (V "size") 1) (V "inc")) (
    "inci" ::= BV.sub 32 (V "inci") 1 ;;
    "inc" ::= A "shell_gaps" (V "inci")) ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0) (
    "i" ::= V "inc" ;;
    WHILE (BV.ult 64 (V "i") (V "size")) (
      "temp" ::= A "mem" (V "dst" + V "i") ;;
      "j" ::= V "i" ;;
      WHILE (BV.ule 64 (V "inc") (V "j") &&? BV.slt 64 (V "temp") (A "mem" (V "dst" + BV.sub 64 (V "j") (V "inc")))) (
        "mem"⟦V "dst" + V "j"⟧ ::= A "mem" (V "dst" + BV.sub 64 (V "j") (V "inc")) ;;
        "j" ::= BV.sub 64 (V "j") (V "inc")) ;;
      "mem"⟦V "dst" + V "j"⟧ ::= V "temp" ;;
      "i" ::= BV.add 64 (V "i") 1) ;;
    IF (V "inc" ==? 1) (
      "go" ::= 0) (
      "inci" ::= BV.sub 32 (V "inci") 1 ;;
      "inc" ::= A "shell_gaps" (V "inci")))

/-- sort.h:832-866. Shell sort of `dst[0 .. size)` with the gaps of `shell_gaps`, each pass a gapped insertion sort. -/
def shell_sort : Proc :=
  proc ["dst", "size"] ["inci", "inc", "i", "temp", "j", "go"] shell_sortBody

def binary_insertion_findBody : Cmd :=
  "l" ::= BV.lit 64 0 ;;
  "r" ::= BV.sub 64 (V "size") 1 ;;
  "c" ::= BV.lshr 64 (V "r") 1 ;;
  IF (BV.slt 64 (V "x") (A "mem" (V "dst"))) (
    RETURN 0) (
    WHEN (BV.slt 64 (A "mem" (V "dst" + V "r")) (V "x")) (RETURN (V "r"))) ;;
  "cx" ::= A "mem" (V "dst" + V "c") ;;
  WHILE BExpr.tt (
    IF (BV.slt 64 (V "x") (V "cx")) (
      WHEN (BV.ule 64 (BV.sub 64 (V "c") (V "l")) 1) (RETURN (V "c")) ;;
      "r" ::= V "c") (
      WHEN (BV.ule 64 (BV.sub 64 (V "r") (V "c")) 1) (RETURN (BV.add 64 (V "c") 1)) ;;
      "l" ::= V "c") ;;
    "c" ::= BV.add 64 (V "l") (BV.lshr 64 (BV.sub 64 (V "r") (V "l")) 1) ;;
    "cx" ::= A "mem" (V "dst" + V "c"))

/-- sort.h:869-906. The insertion point of `x` in the sorted `dst[0 .. size)` by binary search, favouring the right on ties. -/
def binary_insertion_find : Proc :=
  proc ["dst", "x", "size"] ["l", "c", "r", "cx"] binary_insertion_findBody

def binary_insertion_sort_startBody : Cmd :=
  "i" ::= V "start" ;;
  WHILE (BV.ult 64 (V "i") (V "size")) (
    WHEN (!? (BV.sle 64 (A "mem" (V "dst" + BV.sub 64 (V "i") 1)) (A "mem" (V "dst" + V "i")))) (
      "x" ::= A "mem" (V "dst" + V "i") ;;
      "location" ::= CALL "binary_insertion_find" [V "dst", V "x", V "i"] ;;
      "j" ::= BV.sub 64 (V "i") 1 ;;
      "go" ::= 1 ;;
      WHILE (V "go" !=? 0 &&? BV.ule 64 (V "location") (V "j")) (
        "mem"⟦V "dst" + BV.add 64 (V "j") 1⟧ ::= A "mem" (V "dst" + V "j") ;;
        IF (V "j" ==? 0) ("go" ::= 0) ("j" ::= BV.sub 64 (V "j") 1)) ;;
      "mem"⟦V "dst" + V "location"⟧ ::= V "x") ;;
    "i" ::= BV.add 64 (V "i") 1)

/-- sort.h:909-936. Binary insertion sort of `dst[0 .. size)` whose first `start` entries are sorted already. -/
def binary_insertion_sort_start : Proc :=
  proc ["dst", "start", "size"] ["i", "j", "x", "location", "go"] binary_insertion_sort_startBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("shell_sort", shell_sort),
  ("binary_insertion_find", binary_insertion_find),
  ("binary_insertion_sort_start", binary_insertion_sort_start)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap"), ("shell_gaps", 48)]

/-- The library's globals and procedures, for well-formedness (`Wf.lean`): the
library has no driver, so there is no `main`. -/
def library : Program where
  ints := ints
  arrays := arrays
  procs := procs
  main := "main"

end LHL.Bench.Clib.Swensonsort
