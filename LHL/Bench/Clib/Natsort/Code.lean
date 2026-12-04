/-
  SPDX-License-Identifier: Zlib

  natsort strnatcmp.c (2004).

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

namespace LHL.Bench.Clib.Natsort

def nat_isdigitBody : Cmd :=
  "c" ::= BV.cast 8 (V "a") ;;
  IF (V "c" >=? 48 &&? V "c" <=? 57) (RETURN 1) (RETURN 0)

/-- strnatcmp.c:43-47. `isdigit((unsigned char) a)`: 1 for `'0'` to `'9'`, else 0. -/
def nat_isdigit : Proc :=
  proc ["a"] ["c"] nat_isdigitBody

def nat_isspaceBody : Cmd :=
  "c" ::= BV.cast 8 (V "a") ;;
  IF (V "c" ==? 32 ||? V "c" >=? 9 &&? V "c" <=? 13) (RETURN 1) (RETURN 0)

/-- strnatcmp.c:50-54. `isspace((unsigned char) a)`: 1 for space, `\t`, `\n`, `\v`, `\f` and `\r`, else 0. -/
def nat_isspace : Proc :=
  proc ["a"] ["c"] nat_isspaceBody

def nat_toupperBody : Cmd :=
  "c" ::= BV.cast 8 (V "a") ;;
  IF (V "c" >=? 97 &&? V "c" <=? 122) (RETURN (V "c" - 32)) (RETURN (V "c"))

/-- strnatcmp.c:57-61. `toupper((unsigned char) a)` as a `char`: `'a'` to `'z'` mapped to `'A'` to `'Z'`, any other byte unchanged. -/
def nat_toupper : Proc :=
  proc ["a"] ["c"] nat_toupperBody

def compare_rightBody : Cmd :=
  "bias" ::= 0 ;;
  WHILE BExpr.tt (
    ("da" ::= CALL "nat_isdigit" [A "mem" (V "a")] ;;
     "db" ::= CALL "nat_isdigit" [A "mem" (V "b")]) ;;
    IF (V "da" ==? 0 &&? V "db" ==? 0) (
      RETURN (V "bias")) (
      IF (V "da" ==? 0) (
        RETURN (-1)) (
        IF (V "db" ==? 0) (
          RETURN 1) (
          IF (BV.slt 8 (A "mem" (V "a")) (A "mem" (V "b"))) (
            WHEN (V "bias" ==? 0) ("bias" ::= -1)) (
            IF (BV.slt 8 (A "mem" (V "b")) (A "mem" (V "a"))) (
              WHEN (V "bias" ==? 0) ("bias" ::= 1)) (
              WHEN (BV.eq 8 (A "mem" (V "a")) 0 &&? BV.eq 8 (A "mem" (V "b")) 0) (
                RETURN (V "bias"))))))) ;;
    "a" ::= V "a" + 1 ;;
    "b" ::= V "b" + 1) ;;
  RETURN 0

/-- strnatcmp.c:65-92. Compares the digit runs at `a` and `b` as right-aligned numbers: the longer run wins, otherwise the first differing digit (`bias`). -/
def compare_right : Proc :=
  proc ["a", "b"] ["bias", "da", "db"] compare_rightBody

def compare_leftBody : Cmd :=
  WHILE BExpr.tt (
    ("da" ::= CALL "nat_isdigit" [A "mem" (V "a")] ;;
     "db" ::= CALL "nat_isdigit" [A "mem" (V "b")]) ;;
    IF (V "da" ==? 0 &&? V "db" ==? 0) (
      RETURN 0) (
      IF (V "da" ==? 0) (
        RETURN (-1)) (
        IF (V "db" ==? 0) (
          RETURN 1) (
          IF (BV.slt 8 (A "mem" (V "a")) (A "mem" (V "b"))) (
            RETURN (-1)) (
            WHEN (BV.slt 8 (A "mem" (V "b")) (A "mem" (V "a"))) (RETURN 1))))) ;;
    "a" ::= V "a" + 1 ;;
    "b" ::= V "b" + 1) ;;
  RETURN 0

/-- strnatcmp.c:95-114. Compares the digit runs at `a` and `b` as left-aligned digit strings: the first difference decides, a run that ends first is smaller. -/
def compare_left : Proc :=
  proc ["a", "b"] ["da", "db"] compare_leftBody

def strnatcmp0Body : Cmd :=
  WHEN (V "a" ==? 0 ||? V "b" ==? 0) FAIL ;;
  "ai" ::= 0 ;;
  "bi" ::= 0 ;;
  WHILE BExpr.tt (
    "ca" ::= A "mem" (V "a" + V "ai") ;;
    "cb" ::= A "mem" (V "b" + V "bi") ;;
    ("sp" ::= CALL "nat_isspace" [V "ca"] ;;
     WHILE (V "sp" !=? 0) (
       "ai" ::= V "ai" + 1 ;;
       "ca" ::= A "mem" (V "a" + V "ai") ;;
       "sp" ::= CALL "nat_isspace" [V "ca"])) ;;
    ("sp" ::= CALL "nat_isspace" [V "cb"] ;;
     WHILE (V "sp" !=? 0) (
       "bi" ::= V "bi" + 1 ;;
       "cb" ::= A "mem" (V "b" + V "bi") ;;
       "sp" ::= CALL "nat_isspace" [V "cb"])) ;;
    "da" ::= CALL "nat_isdigit" [V "ca"] ;;
    WHEN (V "da" !=? 0) (
      "db" ::= CALL "nat_isdigit" [V "cb"] ;;
      WHEN (V "db" !=? 0) (
        IF (BV.eq 8 (V "ca") 48 ||? BV.eq 8 (V "cb") 48) (
          "fractional" ::= 1) (
          "fractional" ::= 0) ;;
        IF (V "fractional" !=? 0) (
          "result" ::= CALL "compare_left" [V "a" + V "ai", V "b" + V "bi"] ;;
          WHEN (V "result" !=? 0) (RETURN (V "result"))) (
          "result" ::= CALL "compare_right" [V "a" + V "ai", V "b" + V "bi"] ;;
          WHEN (V "result" !=? 0) (RETURN (V "result"))))) ;;
    WHEN (BV.eq 8 (V "ca") 0 &&? BV.eq 8 (V "cb") 0) (RETURN 0) ;;
    WHEN (V "fold_case" !=? 0) (
      "ca" ::= CALL "nat_toupper" [V "ca"] ;;
      "cb" ::= CALL "nat_toupper" [V "cb"]) ;;
    IF (BV.slt 8 (V "ca") (V "cb")) (
      RETURN (-1)) (
      WHEN (BV.slt 8 (V "cb") (V "ca")) (RETURN 1)) ;;
    "ai" ::= V "ai" + 1 ;;
    "bi" ::= V "bi" + 1) ;;
  RETURN 0

/-- strnatcmp.c:117-166. The natural-order comparison of the strings at `a` and `b`, case-folded when `fold_case` is non-zero: -1, 0 or 1. -/
def strnatcmp0 : Proc :=
  proc ["a", "b", "fold_case"] ["ai", "bi", "ca", "cb", "fractional", "result", "sp", "da", "db"] strnatcmp0Body

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("nat_isdigit", nat_isdigit),
  ("nat_isspace", nat_isspace),
  ("nat_toupper", nat_toupper),
  ("compare_right", compare_right),
  ("compare_left", compare_left),
  ("strnatcmp0", strnatcmp0)]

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

end LHL.Bench.Clib.Natsort
