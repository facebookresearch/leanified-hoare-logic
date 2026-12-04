/-
  SPDX-License-Identifier: 0BSD

  toybox 0.8.15.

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

namespace LHL.Bench.Clib.Toybox

def isdigitBody : Cmd :=
  IF (BV.sle 32 48 (V "c") &&? BV.sle 32 (V "c") 57) (RETURN 1) (RETURN 0)

/-- `int isdigit(int c)` of the C library in the "C" locale: 1 for the ASCII digits `'0'..'9'`, 0 otherwise. -/
def isdigit : Proc :=
  proc ["c"] [] isdigitBody

def utf8towcBody : Cmd :=
  WHEN (V "len" !=? 0 &&? A "mem" (V "str") <? 128) (
    "result" ::= A "mem" (V "str") ;;
    "mem"⟦V "wc"⟧ ::= V "result" ;;
    IF (V "result" ==? 0) (RETURN 0) (RETURN 1)) ;;
  "s" ::= V "str" ;;
  "str" ::= V "str" + 1 ;;
  "first" ::= A "mem" (V "s") ;;
  "result" ::= V "first" ;;
  WHEN (BV.ult 32 (V "result") 194 ||? BV.ult 32 244 (V "result")) (RETURN (-1)) ;;
  "mask" ::= BV.lit 32 6 ;;
  WHILE (BV.eq 32 (BV.band 32 (V "first") 192) 192) (
    "len" ::= BV.sub 32 (V "len") 1 ;;
    WHEN (BV.eq 32 (V "len") 0) (RETURN (-2)) ;;
    "c" ::= A "mem" (V "str") ;;
    "str" ::= V "str" + 1 ;;
    WHEN (!? (BV.eq 32 (BV.band 32 (V "c") 192) 128)) (RETURN (-1)) ;;
    "result" ::= BV.bor 32 (BV.shl 32 (V "result") 6) (BV.band 32 (V "c") 63) ;;
    "mask" ::= BV.add 32 (V "mask") 5 ;;
    "first" ::= BV.shl 32 (V "first") 1) ;;
  "result" ::= BV.band 32 (V "result") (BV.sub 32 (BV.shl 32 1 (V "mask")) 1) ;;
  "c" ::= BV.cast 8 (V "str" - V "s") ;;
  IF (V "c" ==? 2) (
    "bound" ::= 128) (
    IF (V "c" ==? 3) ("bound" ::= 2048) ("bound" ::= 65536)) ;;
  WHEN (BV.ult 32 (V "result") (V "bound")) (RETURN (-1)) ;;
  WHEN (BV.ult 32 1114111 (V "result") ||? BV.ule 32 55296 (V "result") &&? BV.ule 32 (V "result") 57343) (
    RETURN (-1)) ;;
  "mem"⟦V "wc"⟧ ::= V "result" ;;
  RETURN (V "str" - V "s")

/-- lib.c:378-404. Decodes the UTF-8 sequence at `str`, of at most `len` bytes, into `*wc`: returns the bytes consumed (0 for a NUL), -1 on an invalid sequence, -2 when `len` bytes end before it does. -/
def utf8towc : Proc :=
  proc ["wc", "str", "len"] ["result", "mask", "first", "s", "c", "bound"] utf8towcBody

def octal_deslashBody : Cmd :=
  "o" ::= V "s" ;;
  WHILE (A "mem" (V "s") !=? 0) (
    "done" ::= 0 ;;
    WHEN (A "mem" (V "s") ==? 92) (
      "oct" ::= BV.lit 32 0 ;;
      "i" ::= BV.lit 32 1 ;;
      "go" ::= 1 ;;
      WHILE (V "go" !=? 0 &&? BV.slt 32 (V "i") 4) (
        "d" ::= CALL "isdigit" [A "mem" (V "s" + V "i")] ;;
        IF (V "d" ==? 0) (
          "go" ::= 0) (
          "oct" ::= BV.sub 32 (BV.add 32 (BV.shl 32 (V "oct") 3) (A "mem" (V "s" + V "i"))) 48 ;;
          "i" ::= BV.add 32 (V "i") 1)) ;;
      WHEN (BV.eq 32 (V "i") 4) (
        "mem"⟦V "o"⟧ ::= BV.cast 8 (V "oct") ;;
        "o" ::= V "o" + 1 ;;
        "s" ::= V "s" + V "i" ;;
        "done" ::= 1)) ;;
    WHEN (V "done" ==? 0) (
      "mem"⟦V "o"⟧ ::= A "mem" (V "s") ;;
      "o" ::= V "o" + 1 ;;
      "s" ::= V "s" + 1)) ;;
  "mem"⟦V "o"⟧ ::= 0

/-- lib.c:1510-1532. Replaces, in place, every backslash followed by three digits in the NUL-terminated string at `s` by the character of their octal value, and moves the NUL accordingly. -/
def octal_deslash : Proc :=
  proc ["s"] ["o", "i", "oct", "d", "go", "done"] octal_deslashBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("isdigit", isdigit),
  ("utf8towc", utf8towc),
  ("octal_deslash", octal_deslash)]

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

end LHL.Bench.Clib.Toybox
