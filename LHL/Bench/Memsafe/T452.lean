/-
  memsafe benchmark `memsafe_452`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T452Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T452

-- Long command sequences (table initialisations) nest deeply, and the
-- largest programs exceed the default elaboration budget.
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def mallocBody : Cmd :=
  IF (G "heap_top" + V "sz" <=? G "mem_cap") (
    G "ret_malloc" ::= G "heap_top" ;;
    G "ret_malloc$b" ::= G "heap_top" ;;
    G "ret_malloc$e" ::= G "heap_top" + V "sz" ;;
    G "heap_top" ::= (G "heap_top" + V "sz" + 16) / 16 * 16) (
    G "ret_malloc" ::= 0 ;;
    G "ret_malloc$b" ::= 0 ;;
    G "ret_malloc$e" ::= 0)

def allocaBody : Cmd :=
  IF (G "stk_top" + V "sz" <=? G "mem_cap" + G "stk_cap") (
    G "ret_alloca" ::= G "stk_top" ;;
    G "ret_alloca$b" ::= G "stk_top" ;;
    G "ret_alloca$e" ::= G "stk_top" + V "sz" ;;
    G "stk_top" ::= (G "stk_top" + V "sz" + 16) / 16 * 16) (
    STOP)

def gallocBody : Cmd :=
  IF (G "heap_top" + V "sz" <=? G "mem_cap") (
    G "ret_galloc" ::= G "heap_top" ;;
    G "ret_galloc$b" ::= G "heap_top" ;;
    G "ret_galloc$e" ::= G "heap_top" + V "sz" ;;
    G "heap_top" ::= (G "heap_top" + V "sz" + 16) / 16 * 16) (
    STOP) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "sz") (
    "mem"⟦G "ret_galloc" + V "i"⟧ ::= 0 ;;
    "mbase"⟦G "ret_galloc" + V "i"⟧ ::= 0 ;;
    "mend"⟦G "ret_galloc" + V "i"⟧ ::= 0 ;;
    "i" ::= V "i" + 1)

def callocBody : Cmd :=
  IF (V "n" * V "m" <? 18446744073709551616) (
    "sz" ::= V "n" * V "m" ;;
    IF (G "heap_top" + V "sz" <=? G "mem_cap") (
      G "ret_calloc" ::= G "heap_top" ;;
      G "ret_calloc$b" ::= G "heap_top" ;;
      G "ret_calloc$e" ::= G "heap_top" + V "sz" ;;
      G "heap_top" ::= (G "heap_top" + V "sz" + 16) / 16 * 16) (
      G "ret_calloc" ::= 0 ;;
      G "ret_calloc$b" ::= 0 ;;
      G "ret_calloc$e" ::= 0) ;;
    WHEN (G "ret_calloc" !=? 0) (
      "i" ::= 0 ;;
      WHILE (V "i" <? V "sz") (
        "mem"⟦G "ret_calloc" + V "i"⟧ ::= 0 ;;
        "mbase"⟦G "ret_calloc" + V "i"⟧ ::= 0 ;;
        "mend"⟦G "ret_calloc" + V "i"⟧ ::= 0 ;;
        "i" ::= V "i" + 1))) (
    G "ret_calloc" ::= 0 ;;
    G "ret_calloc$b" ::= 0 ;;
    G "ret_calloc$e" ::= 0)

def freeBody : Cmd :=
  SKIP

def reallocBody : Cmd :=
  IF (G "heap_top" + V "sz" <=? G "mem_cap") (
    G "ret_realloc" ::= G "heap_top" ;;
    G "ret_realloc$b" ::= G "heap_top" ;;
    G "ret_realloc$e" ::= G "heap_top" + V "sz" ;;
    G "heap_top" ::= (G "heap_top" + V "sz" + 16) / 16 * 16) (
    G "ret_realloc" ::= 0 ;;
    G "ret_realloc$b" ::= 0 ;;
    G "ret_realloc$e" ::= 0) ;;
  WHEN (G "ret_realloc" !=? 0 &&? V "p" !=? 0) (
    "k" ::= V "p$e" - V "p" ;;
    WHEN (V "sz" <? V "k") ("k" ::= V "sz") ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? V "k") (
      ("mem"⟦G "ret_realloc" + V "i"⟧ ::= A "mem" (V "p" + V "i") ;;
       "mbase"⟦G "ret_realloc" + V "i"⟧ ::= A "mbase" (V "p" + V "i") ;;
       "mend"⟦G "ret_realloc" + V "i"⟧ ::= A "mend" (V "p" + V "i")) ;;
      "i" ::= V "i" + 1))

def memcpyBody : Cmd :=
  ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + V "n" <=? V "d$e") ;;
  ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + V "n" <=? V "s$e") ;;
  ("i" ::= 0 ;;
   WHILE (V "i" <? V "n") (
     ("mem"⟦V "d" + V "i"⟧ ::= A "mem" (V "s" + V "i") ;;
      "mbase"⟦V "d" + V "i"⟧ ::= A "mbase" (V "s" + V "i") ;;
      "mend"⟦V "d" + V "i"⟧ ::= A "mend" (V "s" + V "i")) ;;
     "i" ::= V "i" + 1)) ;;
  G "ret_memcpy" ::= V "d" + 0 ;;
  G "ret_memcpy$b" ::= V "d$b" ;;
  G "ret_memcpy$e" ::= V "d$e"

def memmoveBody : Cmd :=
  ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + V "n" <=? V "d$e") ;;
  ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + V "n" <=? V "s$e") ;;
  IF (V "d" <=? V "s") (
    "i" ::= 0 ;;
    WHILE (V "i" <? V "n") (
      ("mem"⟦V "d" + V "i"⟧ ::= A "mem" (V "s" + V "i") ;;
       "mbase"⟦V "d" + V "i"⟧ ::= A "mbase" (V "s" + V "i") ;;
       "mend"⟦V "d" + V "i"⟧ ::= A "mend" (V "s" + V "i")) ;;
      "i" ::= V "i" + 1)) (
    "i" ::= V "n" ;;
    WHILE (V "i" >? 0) (
      "i" ::= V "i" - 1 ;;
      "mem"⟦V "d" + V "i"⟧ ::= A "mem" (V "s" + V "i") ;;
      "mbase"⟦V "d" + V "i"⟧ ::= A "mbase" (V "s" + V "i") ;;
      "mend"⟦V "d" + V "i"⟧ ::= A "mend" (V "s" + V "i"))) ;;
  G "ret_memmove" ::= V "d" + 0 ;;
  G "ret_memmove$b" ::= V "d$b" ;;
  G "ret_memmove$e" ::= V "d$e"

def memsetBody : Cmd :=
  ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + V "n" <=? V "d$e") ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "n") (
    "mem"⟦V "d" + V "i"⟧ ::= BV.cast 8 (V "c") ;;
    "mbase"⟦V "d" + V "i"⟧ ::= 0 ;;
    "mend"⟦V "d" + V "i"⟧ ::= 0 ;;
    "i" ::= V "i" + 1) ;;
  G "ret_memset" ::= V "d" + 0 ;;
  G "ret_memset$b" ::= V "d$b" ;;
  G "ret_memset$e" ::= V "d$e"

def memcmpBody : Cmd :=
  ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + V "n" <=? V "a$e") ;;
  ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + V "n" <=? V "b$e") ;;
  "i" ::= 0 ;;
  "r" ::= 0 ;;
  WHILE (V "r" ==? 0 &&? V "i" <? V "n") (
    "r" ::= A "mem" (V "a" + V "i") - A "mem" (V "b" + V "i") ;;
    "i" ::= V "i" + 1) ;;
  G "ret_memcmp" ::= V "r"

def strlenBody : Cmd :=
  "i" ::= 0 ;;
  ("$a" ::= V "s" + V "i" ;;
   ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "c" !=? 0) (
    "i" ::= V "i" + 1 ;;
    "$a" ::= V "s" + V "i" ;;
    ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_strlen" ::= V "i"

def memchrBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  (G "ret_memchr" ::= 0 ;;
   G "ret_memchr$b" ::= 0 ;;
   G "ret_memchr$e" ::= 0) ;;
  WHILE (V "go" ==? 1 &&? V "i" <? V "n") (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? BV.cast 8 (V "c")) (
      (G "ret_memchr" ::= V "s" + V "i" ;;
       G "ret_memchr$b" ::= V "s$b" ;;
       G "ret_memchr$e" ::= V "s$e") ;;
      "go" ::= 0) (
      "i" ::= V "i" + 1))

def mainBody : Cmd :=
  (G "$in" ::= 1 ;;
   G "$in$b" ::= 1 ;;
   G "$in$e" ::= 1 + G "$n" ;;
   G "heap_top" ::= (1 + G "$n" + 16) / 16 * 16 ;;
   G "stk_top" ::= G "mem_cap") ;;
  (CALL "galloc" [65] ;;
   (G "g_digits" ::= G "ret_galloc" + 0 ;;
    G "g_digits$b" ::= G "ret_galloc$b" ;;
    G "g_digits$e" ::= G "ret_galloc$e") ;;
   (("$v" ::= 46 ;;
     "$a" ::= G "g_digits" + 0 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 0 &&? G "g_digits" + 0 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 47 ;;
     "$a" ::= G "g_digits" + 1 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 1 &&? G "g_digits" + 1 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 48 ;;
     "$a" ::= G "g_digits" + 2 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 2 &&? G "g_digits" + 2 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 49 ;;
     "$a" ::= G "g_digits" + 3 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 3 &&? G "g_digits" + 3 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 50 ;;
     "$a" ::= G "g_digits" + 4 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 4 &&? G "g_digits" + 4 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 51 ;;
     "$a" ::= G "g_digits" + 5 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 5 &&? G "g_digits" + 5 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 52 ;;
     "$a" ::= G "g_digits" + 6 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 6 &&? G "g_digits" + 6 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 53 ;;
     "$a" ::= G "g_digits" + 7 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 7 &&? G "g_digits" + 7 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 54 ;;
     "$a" ::= G "g_digits" + 8 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 8 &&? G "g_digits" + 8 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 55 ;;
     "$a" ::= G "g_digits" + 9 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 9 &&? G "g_digits" + 9 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 56 ;;
     "$a" ::= G "g_digits" + 10 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 10 &&? G "g_digits" + 10 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 57 ;;
     "$a" ::= G "g_digits" + 11 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 11 &&? G "g_digits" + 11 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 65 ;;
     "$a" ::= G "g_digits" + 12 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 12 &&? G "g_digits" + 12 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 66 ;;
     "$a" ::= G "g_digits" + 13 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 13 &&? G "g_digits" + 13 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 67 ;;
     "$a" ::= G "g_digits" + 14 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 14 &&? G "g_digits" + 14 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 68 ;;
     "$a" ::= G "g_digits" + 15 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 15 &&? G "g_digits" + 15 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 69 ;;
     "$a" ::= G "g_digits" + 16 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 16 &&? G "g_digits" + 16 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 70 ;;
     "$a" ::= G "g_digits" + 17 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 17 &&? G "g_digits" + 17 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 71 ;;
     "$a" ::= G "g_digits" + 18 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 18 &&? G "g_digits" + 18 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 72 ;;
     "$a" ::= G "g_digits" + 19 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 19 &&? G "g_digits" + 19 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 73 ;;
     "$a" ::= G "g_digits" + 20 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 20 &&? G "g_digits" + 20 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 74 ;;
     "$a" ::= G "g_digits" + 21 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 21 &&? G "g_digits" + 21 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 75 ;;
     "$a" ::= G "g_digits" + 22 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 22 &&? G "g_digits" + 22 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 76 ;;
     "$a" ::= G "g_digits" + 23 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 23 &&? G "g_digits" + 23 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 77 ;;
     "$a" ::= G "g_digits" + 24 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 24 &&? G "g_digits" + 24 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 78 ;;
     "$a" ::= G "g_digits" + 25 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 25 &&? G "g_digits" + 25 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 79 ;;
     "$a" ::= G "g_digits" + 26 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 26 &&? G "g_digits" + 26 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 80 ;;
     "$a" ::= G "g_digits" + 27 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 27 &&? G "g_digits" + 27 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 81 ;;
     "$a" ::= G "g_digits" + 28 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 28 &&? G "g_digits" + 28 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 82 ;;
     "$a" ::= G "g_digits" + 29 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 29 &&? G "g_digits" + 29 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 83 ;;
     "$a" ::= G "g_digits" + 30 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 30 &&? G "g_digits" + 30 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 84 ;;
     "$a" ::= G "g_digits" + 31 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 31 &&? G "g_digits" + 31 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 85 ;;
     "$a" ::= G "g_digits" + 32 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 32 &&? G "g_digits" + 32 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 86 ;;
     "$a" ::= G "g_digits" + 33 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 33 &&? G "g_digits" + 33 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 87 ;;
     "$a" ::= G "g_digits" + 34 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 34 &&? G "g_digits" + 34 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 88 ;;
     "$a" ::= G "g_digits" + 35 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 35 &&? G "g_digits" + 35 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 89 ;;
     "$a" ::= G "g_digits" + 36 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 36 &&? G "g_digits" + 36 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 90 ;;
     "$a" ::= G "g_digits" + 37 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 37 &&? G "g_digits" + 37 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 97 ;;
     "$a" ::= G "g_digits" + 38 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 38 &&? G "g_digits" + 38 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 98 ;;
     "$a" ::= G "g_digits" + 39 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 39 &&? G "g_digits" + 39 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 99 ;;
     "$a" ::= G "g_digits" + 40 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 40 &&? G "g_digits" + 40 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 100 ;;
     "$a" ::= G "g_digits" + 41 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 41 &&? G "g_digits" + 41 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 101 ;;
     "$a" ::= G "g_digits" + 42 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 42 &&? G "g_digits" + 42 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 102 ;;
     "$a" ::= G "g_digits" + 43 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 43 &&? G "g_digits" + 43 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 103 ;;
     "$a" ::= G "g_digits" + 44 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 44 &&? G "g_digits" + 44 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 104 ;;
     "$a" ::= G "g_digits" + 45 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 45 &&? G "g_digits" + 45 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 105 ;;
     "$a" ::= G "g_digits" + 46 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 46 &&? G "g_digits" + 46 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 106 ;;
     "$a" ::= G "g_digits" + 47 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 47 &&? G "g_digits" + 47 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 107 ;;
     "$a" ::= G "g_digits" + 48 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 48 &&? G "g_digits" + 48 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 108 ;;
     "$a" ::= G "g_digits" + 49 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 49 &&? G "g_digits" + 49 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 109 ;;
     "$a" ::= G "g_digits" + 50 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 50 &&? G "g_digits" + 50 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 110 ;;
     "$a" ::= G "g_digits" + 51 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 51 &&? G "g_digits" + 51 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 111 ;;
     "$a" ::= G "g_digits" + 52 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 52 &&? G "g_digits" + 52 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 112 ;;
     "$a" ::= G "g_digits" + 53 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 53 &&? G "g_digits" + 53 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 113 ;;
     "$a" ::= G "g_digits" + 54 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 54 &&? G "g_digits" + 54 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 114 ;;
     "$a" ::= G "g_digits" + 55 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 55 &&? G "g_digits" + 55 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 115 ;;
     "$a" ::= G "g_digits" + 56 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 56 &&? G "g_digits" + 56 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 116 ;;
     "$a" ::= G "g_digits" + 57 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 57 &&? G "g_digits" + 57 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 117 ;;
     "$a" ::= G "g_digits" + 58 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 58 &&? G "g_digits" + 58 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 118 ;;
     "$a" ::= G "g_digits" + 59 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 59 &&? G "g_digits" + 59 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 119 ;;
     "$a" ::= G "g_digits" + 60 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 60 &&? G "g_digits" + 60 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 120 ;;
     "$a" ::= G "g_digits" + 61 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 61 &&? G "g_digits" + 61 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 121 ;;
     "$a" ::= G "g_digits" + 62 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 62 &&? G "g_digits" + 62 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 122 ;;
     "$a" ::= G "g_digits" + 63 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 63 &&? G "g_digits" + 63 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_digits" + 64 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + 64 &&? G "g_digits" + 64 + 1 <=? G "g_digits$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [7] ;;
   G "g_out" ::= G "ret_galloc" + 0 ;;
   G "g_out$b" ::= G "ret_galloc$b" ;;
   G "g_out$e" ::= G "ret_galloc$e") ;;
  CALL "make_text" [G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
  (G "h_s" ::= G "ret_make_text" + 0 ;;
   G "h_s$b" ::= G "ret_make_text$b" ;;
   G "h_s$e" ::= G "ret_make_text$e") ;;
  IF (G "h_s" ==? 0) (
    G "h_nomem" ::= 1) (
    CALL "radix_parse" [G "h_s" + 0, G "h_s$b", G "h_s$e"] ;;
    G "h_x" ::= G "ret_radix_parse" ;;
    CALL "radix_print" [G "h_x"] ;;
    G "h_p" ::= G "ret_radix_print" + 0 ;;
    G "h_p$b" ::= G "ret_radix_print$b" ;;
    G "h_p$e" ::= G "ret_radix_print$e")

def radix_parseBody : Cmd :=
  "x" ::= 0 ;;
  "e" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "e" <? 36) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 0) (
        "go" ::= 0) (
        ("$a" ::= V "s" + 0 ;;
         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        CALL "find_char" [G "g_digits" + 0, G "g_digits$b", G "g_digits$e", V "c"] ;;
        ("d" ::= G "ret_find_char" + 0 ;;
         "d$b" ::= G "ret_find_char$b" ;;
         "d$e" ::= G "ret_find_char$e") ;;
        IF (V "d" ==? 0) (
          "go" ::= 0) (
          "x" ::= BV.bor 32 (V "x") (BV.shl 32 (BV.cast 32 (V "d" - G "g_digits")) (V "e")) ;;
          "e" ::= V "e" + 6 ;;
          "s" ::= V "s" + 1 ;;
          "s$b" ::= V "s$b" ;;
          "s$e" ::= V "s$e"))) (
      "go" ::= 0)) ;;
  WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
  G "ret_radix_parse" ::= V "x" ;;
  RET

def radix_printBody : Cmd :=
  "x" ::= BV.cast 32 (V "v") ;;
  ("p" ::= G "g_out" + 0 ;;
   "p$b" ::= G "g_out$b" ;;
   "p$e" ::= G "g_out$e") ;;
  WHILE (V "x" !=? 0) (
    ("$a" ::= G "g_digits" + BV.band 32 (V "x") 63 ;;
     ASSERT (G "g_digits$b" <=? G "g_digits" + BV.band 32 (V "x") 63 &&? G "g_digits" + BV.band 32 (V "x") 63 + 1 <=? G "g_digits$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= V "c" ;;
     "$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("p" ::= V "p" + 1 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "x" ::= BV.lshr 32 (V "x") 6) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_radix_print" ::= G "g_out" + 0 ;;
   G "ret_radix_print$b" ::= G "g_out$b" ;;
   G "ret_radix_print$e" ::= G "g_out$e") ;;
  RET

def find_charBody : Cmd :=
  CALL "char_or_end" [V "s" + 0, V "s$b", V "s$e", V "c"] ;;
  ("r" ::= G "ret_char_or_end" + 0 ;;
   "r$b" ::= G "ret_char_or_end$b" ;;
   "r$e" ::= G "ret_char_or_end$e") ;;
  ("$a" ::= V "r" + 0 ;;
   ASSERT (V "r$b" <=? V "r" + 0 &&? V "r" + 0 + 1 <=? V "r$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "x" ==? BV.cast 8 (V "c")) (
    (G "ret_find_char" ::= V "r" + 0 ;;
     G "ret_find_char$b" ::= V "r$b" ;;
     G "ret_find_char$e" ::= V "r$e") ;;
    RET) (
    (G "ret_find_char" ::= 0 ;;
     G "ret_find_char$b" ::= 0 ;;
     G "ret_find_char$e" ::= 0) ;;
    RET)

def char_or_endBody : Cmd :=
  "c" ::= BV.cast 8 (V "c") ;;
  WHEN (V "c" ==? 0) (
    CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
    ("s" ::= V "s" + G "ret_strlen" ;;
     "s$b" ::= V "s$b" ;;
     "s$e" ::= V "s$e") ;;
    (G "ret_char_or_end" ::= V "s" + 0 ;;
     G "ret_char_or_end$b" ::= V "s$b" ;;
     G "ret_char_or_end$e" ::= V "s$e") ;;
    RET) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? 0) (
      "go" ::= 0) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "x" ==? V "c") (
        "go" ::= 0) (
        "s" ::= V "s" + 1 ;;
        "s$b" ::= V "s$b" ;;
        "s$e" ::= V "s$e"))) ;;
  (G "ret_char_or_end" ::= V "s" + 0 ;;
   G "ret_char_or_end$b" ::= V "s$b" ;;
   G "ret_char_or_end$e" ::= V "s$e") ;;
  RET

def make_textBody : Cmd :=
  CALL "malloc" [BV.add 64 (V "k") 1] ;;
  ("t" ::= G "ret_malloc" + 0 ;;
   "t$b" ::= G "ret_malloc$b" ;;
   "t$e" ::= G "ret_malloc$e") ;;
  WHEN (V "t" ==? 0) (
    (G "ret_make_text" ::= 0 ;;
     G "ret_make_text$b" ::= 0 ;;
     G "ret_make_text$e" ::= 0) ;;
    RET) ;;
  CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "p" + 0, V "p$b", V "p$e", V "k"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "t" + V "k" ;;
   ASSERT (V "t$b" <=? V "t" + V "k" &&? V "t" + V "k" + 1 <=? V "t$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_make_text" ::= V "t" + 0 ;;
   G "ret_make_text$b" ::= V "t$b" ;;
   G "ret_make_text$e" ::= V "t$e") ;;
  RET

/-- A radix-64 text form of 32-bit values, least significant digit first, over a
65-byte constant alphabet (64 digits and a 0), a global object `g_digits`:
`.`, `/`, `0`-`9`, `A`-`Z`, `a`-`z`.

* `radix_parse(s)`: up to six digits of the string `s` (it stops at the 0 or
 at a byte that is not a digit, found with `find_char` in the alphabet), digit
 `i` contributing its value shifted left by `6 i` bits, 32-bit unsigned (the
 sixth digit's top bits fall off). The result is the 32-bit value read as
 signed, widened to 64 bits.
* `radix_print(v)`: the digits of `v` as a 32-bit unsigned value into a static buffer of 7
 bytes (a global object `g_out`), then a 0; returns the buffer.

The harness: `radix_parse` on `make_text` of the whole input (checked for
NULL), then `radix_print` on its result. The two global objects are allocated
(zeroed) and the alphabet stored after `INPUT`, as C's static storage. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("ret_char_or_end" : GVar), ("ret_char_or_end$b" : GVar), ("ret_char_or_end$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("ret_radix_print" : GVar), ("ret_radix_print$b" : GVar), ("ret_radix_print$e" : GVar), ("ret_radix_parse" : GVar), ("h_nomem" : GVar), ("h_x" : GVar), ("g_digits" : GVar), ("g_digits$b" : GVar), ("g_digits$e" : GVar), ("g_out" : GVar), ("g_out$b" : GVar), ("g_out$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar)]
  arrays := [("mem", G "mem_cap" + G "stk_cap"), ("mbase", G "mem_cap" + G "stk_cap"), ("mend", G "mem_cap" + G "stk_cap")]
  procs := [
    (("malloc", proc ["sz"] ["$a", "$v"] mallocBody) : PName × Proc),
    (("alloca", proc ["sz"] ["$a", "$v"] allocaBody) : PName × Proc),
    (("galloc", proc ["sz"] ["i", "$a", "$v"] gallocBody) : PName × Proc),
    (("calloc", proc ["n", "m"] ["sz", "i", "$a", "$v"] callocBody) : PName × Proc),
    (("free", proc ["p", "p$b", "p$e"] ["$a", "$v"] freeBody) : PName × Proc),
    (("realloc", proc ["p", "p$b", "p$e", "sz"] ["i", "k", "$a", "$v"] reallocBody) : PName × Proc),
    (("memcpy", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memcpyBody) : PName × Proc),
    (("memmove", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memmoveBody) : PName × Proc),
    (("memset", proc ["d", "d$b", "d$e", "c", "n"] ["i", "$a", "$v"] memsetBody) : PName × Proc),
    (("memcmp", proc ["a", "a$b", "a$e", "b", "b$b", "b$e", "n"] ["i", "r", "$a", "$v"] memcmpBody) : PName × Proc),
    (("strlen", proc ["s", "s$b", "s$e"] ["i", "c", "$a", "$v"] strlenBody) : PName × Proc),
    (("memchr", proc ["s", "s$b", "s$e", "c", "n"] ["i", "x", "go", "$a", "$v"] memchrBody) : PName × Proc),
    (("main", proc [] ["$a", "$v"] mainBody) : PName × Proc),
    (("radix_parse", proc ["s", "s$b", "s$e"] ["d", "d$b", "d$e", "e", "x", "c", "go", "$a", "$v"] radix_parseBody) : PName × Proc),
    (("radix_print", proc ["v"] ["p", "p$b", "p$e", "x", "c", "$a", "$v"] radix_printBody) : PName × Proc),
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["r", "r$b", "r$e", "x", "$a", "$v"] find_charBody) : PName × Proc),
    (("char_or_end", proc ["s", "s$b", "s$e", "c"] ["x", "go", "$a", "$v"] char_or_endBody) : PName × Proc),
    (("make_text", proc ["p", "p$b", "p$e", "k"] ["t", "t$b", "t$e", "$a", "$v"] make_textBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `4096` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 4096 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T452
