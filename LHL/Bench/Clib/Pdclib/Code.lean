/-
  SPDX-License-Identifier: CC0-1.0

  PDCLib, the Public Domain C Library (0.6 snapshot).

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

namespace LHL.Bench.Clib.Pdclib

def tolowerBody : Cmd :=
  WHEN (V "c" <? -1 ||? V "c" >? 255) FAIL ;;
  IF (V "c" ==? -1) (
    RETURN 0) (
    IF (V "c" >=? 65 &&? V "c" <=? 90) (RETURN (V "c" + 32)) (RETURN (V "c")))

/-- tolower.c:13-16. `tolower(c)` in the "C" locale: `'A'` to `'Z'` lowered, `EOF` mapped to 0 (the table's entry), any other byte unchanged. -/
def tolower : Proc :=
  proc ["c"] [] tolowerBody

def memchrBody : Cmd :=
  "p" ::= V "s" ;;
  WHILE (!? (BV.eq 64 (V "n") 0)) (
    "n" ::= BV.sub 64 (V "n") 1 ;;
    WHEN (BV.eq 8 (A "mem" (V "p")) (V "c")) (RETURN (V "p")) ;;
    "p" ::= V "p" + 1) ;;
  RETURN 0

/-- memchr.c:11-26. The address of the first of the `n` bytes from `s` equal to `(unsigned char) c`, or NULL (0). -/
def memchr : Proc :=
  proc ["s", "c", "n"] ["p"] memchrBody

def «_PDCLIB_strtox_mainBody» : Cmd :=
  "rc" ::= BV.lit 64 0 ;;
  "digit" ::= -1 ;;
  "limval" ::= BV.udiv 64 (V "limit") (V "base") ;;
  "limdigit" ::= BV.urem 64 (V "limit") (V "base") ;;
  ("c" ::= BV.cast 8 (A "mem" (A "mem" (V "p"))) ;;
   "lc" ::= CALL "tolower" [V "c"] ;;
   "x" ::= CALL "memchr" [G "_PDCLIB_digits", V "lc", V "base"]) ;;
  WHILE (V "x" !=? 0) (
    "digit" ::= V "x" - G "_PDCLIB_digits" ;;
    IF (BV.ult 64 (V "rc") (V "limval") ||? BV.eq 64 (V "rc") (V "limval") &&? V "digit" <=? V "limdigit") (
      "rc" ::= BV.add 64 (BV.mul 64 (V "rc") (V "base")) (V "digit") ;;
      "mem"⟦V "p"⟧ ::= A "mem" (V "p") + 1) (
      G "errno" ::= 34 ;;
      ("c" ::= BV.cast 8 (A "mem" (A "mem" (V "p"))) ;;
       "lc" ::= CALL "tolower" [V "c"] ;;
       "x" ::= CALL "memchr" [G "_PDCLIB_digits", V "lc", V "base"]) ;;
      WHILE (V "x" !=? 0) (
        "mem"⟦V "p"⟧ ::= A "mem" (V "p") + 1 ;;
        "c" ::= BV.cast 8 (A "mem" (A "mem" (V "p"))) ;;
        "lc" ::= CALL "tolower" [V "c"] ;;
        "x" ::= CALL "memchr" [G "_PDCLIB_digits", V "lc", V "base"]) ;;
      "mem"⟦V "sign"⟧ ::= 43 ;;
      RETURN (V "error")) ;;
    "c" ::= BV.cast 8 (A "mem" (A "mem" (V "p"))) ;;
    "lc" ::= CALL "tolower" [V "c"] ;;
    "x" ::= CALL "memchr" [G "_PDCLIB_digits", V "lc", V "base"]) ;;
  WHEN (V "digit" ==? -1) (
    "mem"⟦V "p"⟧ ::= 0 ;;
    RETURN 0) ;;
  RETURN (V "rc")

/-- _PDCLIB_strtox_main.c:14-55. Parses the base-`base` digits at `*p`, advancing `*p` past them: their value, or `error` (with `errno = ERANGE` and `*sign = '+'`) when it exceeds `limit`; with no digit, 0 and `*p = NULL`. -/
def «_PDCLIB_strtox_main» : Proc :=
  proc ["p", "base", "error", "limit", "sign"] ["rc", "digit", "x", "limval", "limdigit", "c", "lc"] «_PDCLIB_strtox_mainBody»

def «_PDCLIB_bigint_from_digitBody» : Cmd :=
  IF (BV.ult 32 0 (V "digit")) ("mem"⟦V "bigint"⟧ ::= 1) ("mem"⟦V "bigint"⟧ ::= 0) ;;
  "mem"⟦V "bigint" + 1 + 0⟧ ::= V "digit"

/-- _PDCLIB_bigint_from_digit.c:11-15. `*bigint` set to the one-digit number `digit`: `size` 1, or 0 when `digit` is 0, and `data[0] = digit`. -/
def «_PDCLIB_bigint_from_digit» : Proc :=
  proc ["bigint", "digit"] [] «_PDCLIB_bigint_from_digitBody»

def «_PDCLIB_bigint_from_bigintBody» : Cmd :=
  "i" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "i") (A "mem" (V "other"))) (
    "mem"⟦V "bigint" + 1 + V "i"⟧ ::= A "mem" (V "other" + 1 + V "i") ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  "mem"⟦V "bigint"⟧ ::= A "mem" (V "other")

/-- _PDCLIB_bigint_from_bigint.c:11-21. `*bigint` set to a copy of `*other`: its `size` digits, then its `size`. -/
def «_PDCLIB_bigint_from_bigint» : Proc :=
  proc ["bigint", "other"] ["i"] «_PDCLIB_bigint_from_bigintBody»

def «_PDCLIB_bigint_mulBody» : Cmd :=
  "s" ::= A "mem" (V "other") ;;
  "b" ::= A "mem" (V "bigint") ;;
  WHEN (BV.eq 64 (V "s") 0 ||? BV.eq 64 (V "b") 0) (
    CALL "_PDCLIB_bigint_from_digit" [V "bigint", 0] ;;
    RET) ;;
  "result" ::= G "stack" ;;
  "mem"⟦V "result"⟧ ::= BV.add 64 (V "s") (V "b") ;;
  "k" ::= 0 ;;
  WHILE (V "k" <? 35) (
    "mem"⟦V "result" + 1 + V "k"⟧ ::= 0 ;;
    "k" ::= V "k" + 1) ;;
  IF (BV.ule 64 (V "s") (V "b")) (
    "small" ::= V "other" ;;
    "big" ::= V "bigint") (
    "small" ::= V "bigint" ;;
    "big" ::= V "other") ;;
  "s" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "s") (A "mem" (V "small"))) (
    "t" ::= BV.lit 64 0 ;;
    "b" ::= BV.lit 64 0 ;;
    WHILE (BV.ult 64 (V "b") (A "mem" (V "big"))) (
      "t" ::= BV.add 64 (V "t") (BV.add 64 (A "mem" (V "result" + 1 + (V "s" + V "b"))) (BV.mul 64 (A "mem" (V "small" + 1 + V "s")) (A "mem" (V "big" + 1 + V "b")))) ;;
      "mem"⟦V "result" + 1 + (V "s" + V "b")⟧ ::= BV.band 64 (V "t") 4294967295 ;;
      "t" ::= BV.lshr 64 (V "t") 32 ;;
      "b" ::= BV.add 64 (V "b") 1) ;;
    "mem"⟦V "result" + 1 + (V "s" + V "b")⟧ ::= BV.band 64 (V "t") 4294967295 ;;
    "s" ::= BV.add 64 (V "s") 1) ;;
  WHILE (A "mem" (V "result" + 1 + BV.sub 64 (A "mem" (V "result")) 1) ==? 0) (
    "mem"⟦V "result"⟧ ::= BV.sub 64 (A "mem" (V "result")) 1) ;;
  CALL "_PDCLIB_bigint_from_bigint" [V "bigint", V "result"]

/-- _PDCLIB_bigint_mul.c:11-61. `*bigint` set to `*bigint * *other` (schoolbook multiplication into a zeroed `result`, normalized, copied back); 0 when either has no digit. -/
def «_PDCLIB_bigint_mul» : Proc :=
  proc ["bigint", "other"] ["s", "b", "result", "small", "big", "t", "k"] «_PDCLIB_bigint_mulBody»

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("tolower", tolower),
  ("memchr", memchr),
  ("_PDCLIB_strtox_main", «_PDCLIB_strtox_main»),
  ("_PDCLIB_bigint_from_digit", «_PDCLIB_bigint_from_digit»),
  ("_PDCLIB_bigint_from_bigint", «_PDCLIB_bigint_from_bigint»),
  ("_PDCLIB_bigint_mul", «_PDCLIB_bigint_mul»)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap", "_PDCLIB_digits", "errno", "stack"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

/-- The library's globals and procedures, for well-formedness (`Wf.lean`): the
library has no driver, so there is no `main`. -/
def library : Program where
  ints := ints
  arrays := arrays
  procs := procs
  main := "main"

end LHL.Bench.Clib.Pdclib
