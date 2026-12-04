/-
  SPDX-License-Identifier: BSD-3-Clause AND MIT AND LicenseRef-Cygnus-1994

  picolibc (1.8.12).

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

namespace LHL.Bench.Clib.Picolibc

def isdigitBody : Cmd :=
  IF (BV.sle 32 48 (V "c") &&? BV.sle 32 (V "c") 57) (RETURN 1) (RETURN 0)

/-- isdigit.c:73-81. 1 when `c` is a decimal digit `'0' .. '9'`, else 0. -/
def isdigit : Proc :=
  proc ["c"] [] isdigitBody

def memchrBody : Cmd :=
  "d" ::= BV.cast 8 (V "c") ;;
  WHILE (V "length" !=? 0) (
    "length" ::= BV.sub 64 (V "length") 1 ;;
    WHEN (A "mem" (V "src") ==? V "d") (RETURN (V "src")) ;;
    "src" ::= V "src" + 1) ;;
  RETURN 0

/-- memchr.c:54-111. The first cell of `[src, src + length)` holding `(unsigned char)c`, or 0. -/
def memchr : Proc :=
  proc ["src", "c", "length"] ["d"] memchrBody

def memcmpBody : Cmd :=
  "s1" ::= V "m1" ;;
  "s2" ::= V "m2" ;;
  WHILE (V "n" !=? 0) (
    "n" ::= BV.sub 64 (V "n") 1 ;;
    WHEN (A "mem" (V "s1") !=? A "mem" (V "s2")) (
      RETURN (A "mem" (V "s1") - A "mem" (V "s2"))) ;;
    "s1" ::= V "s1" + 1 ;;
    "s2" ::= V "s2" + 1) ;;
  RETURN 0

/-- memcmp.c:51-103. The difference of the first differing bytes of `[m1, m1 + n)` and `[m2, m2 + n)`, or 0. -/
def memcmp : Proc :=
  proc ["m1", "m2", "n"] ["s1", "s2"] memcmpBody

def strverscmpBody : Cmd :=
  "l" ::= V "l0" ;;
  "r" ::= V "r0" ;;
  "z" ::= 1 ;;
  "dp" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (A "mem" (V "l" + V "i") ==? A "mem" (V "r" + V "i")) (
    "c" ::= A "mem" (V "l" + V "i") ;;
    WHEN (V "c" ==? 0) (RETURN 0) ;;
    "t" ::= CALL "isdigit" [V "c"] ;;
    IF (V "t" ==? 0) (
      "dp" ::= V "i" + 1 ;;
      "z" ::= 1) (
      WHEN (V "c" !=? 48) ("z" ::= 0)) ;;
    "i" ::= V "i" + 1) ;;
  IF (BV.ult 32 (A "mem" (V "l" + V "dp")) 58 &&? BV.ult 32 (A "mem" (V "r" + V "dp")) 58) (
    "j" ::= V "i" ;;
    "t" ::= CALL "isdigit" [A "mem" (V "l" + V "j")] ;;
    WHILE (V "t" !=? 0) (
      "u" ::= CALL "isdigit" [A "mem" (V "r" + V "j")] ;;
      WHEN (V "u" ==? 0) (RETURN 1) ;;
      "j" ::= V "j" + 1 ;;
      "t" ::= CALL "isdigit" [A "mem" (V "l" + V "j")]) ;;
    "u" ::= CALL "isdigit" [A "mem" (V "r" + V "j")] ;;
    WHEN (V "u" !=? 0) (RETURN (-1))) (
    WHEN (V "z" !=? 0 &&? V "dp" <? V "i") (
      "t" ::= CALL "isdigit" [A "mem" (V "l" + V "i")] ;;
      IF (V "t" !=? 0) (
        RETURN (BV.cast 8 (A "mem" (V "l" + V "i") - 48) - BV.cast 8 (A "mem" (V "r" + V "i") - 48))) (
        "u" ::= CALL "isdigit" [A "mem" (V "r" + V "i")] ;;
        WHEN (V "u" !=? 0) (
          RETURN (BV.cast 8 (A "mem" (V "l" + V "i") - 48) - BV.cast 8 (A "mem" (V "r" + V "i") - 48)))))) ;;
  RETURN (A "mem" (V "l" + V "i") - A "mem" (V "r" + V "i"))

/-- strverscmp.c:63-98. Compare the strings at `l0` and `r0` in version order: negative, 0 or positive. -/
def strverscmp : Proc :=
  proc ["l0", "r0"] ["l", "r", "i", "dp", "j", "z", "c", "t", "u"] strverscmpBody

def «__utoaBody» : Cmd :=
  WHEN (BV.slt 32 (V "base") 2 ||? BV.slt 32 36 (V "base")) (
    "mem"⟦V "str"⟧ ::= 0 ;;
    RETURN 0) ;;
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0) (
    "remainder" ::= BV.urem 32 (V "value") (V "base") ;;
    IF (BV.ult 32 (V "remainder") 10) (
      "mem"⟦V "str" + V "i"⟧ ::= 48 + V "remainder") (
      "mem"⟦V "str" + V "i"⟧ ::= 87 + V "remainder") ;;
    "i" ::= V "i" + 1 ;;
    "value" ::= BV.udiv 32 (V "value") (V "base") ;;
    WHEN (V "value" ==? 0) ("go" ::= 0)) ;;
  "mem"⟦V "str" + V "i"⟧ ::= 0 ;;
  "j" ::= 0 ;;
  "i" ::= V "i" - 1 ;;
  WHILE (V "j" <? V "i") (
    "c" ::= A "mem" (V "str" + V "j") ;;
    "mem"⟦V "str" + V "j"⟧ ::= A "mem" (V "str" + V "i") ;;
    "mem"⟦V "str" + V "i"⟧ ::= V "c" ;;
    "j" ::= V "j" + 1 ;;
    "i" ::= V "i" - 1) ;;
  RETURN (V "str")

/-- utoa.c:32-63. Write `value` in base `base` (2 to 36, lower-case digits) at `str`, NUL-terminated; return `str`, or write the empty string and return 0 for another base. -/
def «__utoa» : Proc :=
  proc ["value", "str", "base"] ["i", "j", "remainder", "c", "go"] «__utoaBody»

def memmemBody : Cmd :=
  "hs" ::= V "haystack" ;;
  "ne" ::= V "needle" ;;
  WHEN (V "ne_len" ==? 0) (RETURN (V "hs")) ;;
  WHEN (V "ne_len" ==? 1) (
    "r" ::= CALL "memchr" [V "hs", A "mem" (V "ne"), V "hs_len"] ;;
    RETURN (V "r")) ;;
  WHEN (BV.ult 64 (V "hs_len") (V "ne_len")) (RETURN 0) ;;
  "end" ::= V "hs" + V "hs_len" - V "ne_len" ;;
  WHEN (V "ne_len" ==? 2) (
    "nw" ::= BV.bor 32 (BV.shl 32 (A "mem" (V "ne")) 16) (A "mem" (V "ne" + 1)) ;;
    "hw" ::= BV.bor 32 (BV.shl 32 (A "mem" (V "hs")) 16) (A "mem" (V "hs" + 1)) ;;
    "hs" ::= V "hs" + 1 ;;
    WHILE (V "hs" <=? V "end" &&? V "hw" !=? V "nw") (
      "hs" ::= V "hs" + 1 ;;
      "hw" ::= BV.bor 32 (BV.shl 32 (V "hw") 16) (A "mem" (V "hs"))) ;;
    IF (V "hw" ==? V "nw") (RETURN (V "hs" - 1)) (RETURN 0)) ;;
  WHEN (BV.ult 64 256 (V "ne_len")) FAIL ;;
  "m1" ::= BV.sub 64 (V "ne_len") 1 ;;
  "offset" ::= BV.lit 64 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 256) (
    "shift"⟦V "i"⟧ ::= 0 ;;
    "i" ::= V "i" + 1) ;;
  "i" ::= BV.lit 64 1 ;;
  WHILE (BV.ult 64 (V "i") (V "m1")) (
    "shift"⟦BV.urem 64 (BV.sub 64 (A "mem" (V "ne" + V "i")) (BV.shl 64 (A "mem" (V "ne" + V "i" - 1)) 3)) 256⟧ ::= BV.cast 8 (V "i") ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  "shift1" ::= BV.sub 64 (V "m1") (A "shift" (BV.urem 64 (BV.sub 64 (A "mem" (V "ne" + V "m1")) (BV.shl 64 (A "mem" (V "ne" + V "m1" - 1)) 3)) 256)) ;;
  "shift"⟦BV.urem 64 (BV.sub 64 (A "mem" (V "ne" + V "m1")) (BV.shl 64 (A "mem" (V "ne" + V "m1" - 1)) 3)) 256⟧ ::= BV.cast 8 (V "m1") ;;
  WHILE (V "hs" <=? V "end") (
    "hs" ::= V "hs" + V "m1" ;;
    "tmp" ::= A "shift" (BV.urem 64 (BV.sub 64 (A "mem" (V "hs")) (BV.shl 64 (A "mem" (V "hs" - 1)) 3)) 256) ;;
    WHILE (V "hs" <=? V "end" &&? V "tmp" ==? 0) (
      "hs" ::= V "hs" + V "m1" ;;
      "tmp" ::= A "shift" (BV.urem 64 (BV.sub 64 (A "mem" (V "hs")) (BV.shl 64 (A "mem" (V "hs" - 1)) 3)) 256)) ;;
    "hs" ::= V "hs" - V "tmp" ;;
    WHEN (!? (BV.ult 64 (V "tmp") (V "m1"))) (
      IF (BV.ule 64 (V "m1") 15) (
        "go" ::= 1) (
        "r" ::= CALL "memcmp" [V "hs" + V "offset", V "ne" + V "offset", 8] ;;
        IF (V "r" ==? 0) ("go" ::= 1) ("go" ::= 0)) ;;
      WHEN (V "go" !=? 0) (
        "r" ::= CALL "memcmp" [V "hs", V "ne", V "m1"] ;;
        WHEN (V "r" ==? 0) (RETURN (V "hs")) ;;
        IF (BV.ule 64 8 (V "offset")) (
          "offset" ::= BV.sub 64 (V "offset") 8) (
          "offset" ::= BV.sub 64 (V "m1") 8)) ;;
      "hs" ::= V "hs" + V "shift1")) ;;
  RETURN 0

/-- memmem.c:115-183. The first occurrence of `[needle, needle + ne_len)` in `[haystack, haystack + hs_len)`, or 0; `haystack` for an empty needle. -/
def memmem : Proc :=
  proc ["haystack", "hs_len", "needle", "ne_len"] ["hs", "ne", "end", "nw", "hw", "tmp", "shift1", "m1", "offset", "i", "r", "go"] memmemBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("isdigit", isdigit),
  ("memchr", memchr),
  ("memcmp", memcmp),
  ("strverscmp", strverscmp),
  ("__utoa", «__utoa»),
  ("memmem", memmem)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap"), ("shift", 256)]

/-- The library's globals and procedures, for well-formedness (`Wf.lean`): the
library has no driver, so there is no `main`. -/
def library : Program where
  ints := ints
  arrays := arrays
  procs := procs
  main := "main"

end LHL.Bench.Clib.Picolibc
