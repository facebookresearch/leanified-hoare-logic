/-
  memsafe benchmark `memsafe_4062`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T4062Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T4062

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
  ((CALL "galloc" [17] ;;
    (G "g_dig" ::= G "ret_galloc" + 0 ;;
     G "g_dig$b" ::= G "ret_galloc$b" ;;
     G "g_dig$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 48 ;;
     "$a" ::= G "g_dig" + 0 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 0 &&? G "g_dig" + 0 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 49 ;;
     "$a" ::= G "g_dig" + 1 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 1 &&? G "g_dig" + 1 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 50 ;;
     "$a" ::= G "g_dig" + 2 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 2 &&? G "g_dig" + 2 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 51 ;;
     "$a" ::= G "g_dig" + 3 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 3 &&? G "g_dig" + 3 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 52 ;;
     "$a" ::= G "g_dig" + 4 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 4 &&? G "g_dig" + 4 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 53 ;;
     "$a" ::= G "g_dig" + 5 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 5 &&? G "g_dig" + 5 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 54 ;;
     "$a" ::= G "g_dig" + 6 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 6 &&? G "g_dig" + 6 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 55 ;;
     "$a" ::= G "g_dig" + 7 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 7 &&? G "g_dig" + 7 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 56 ;;
     "$a" ::= G "g_dig" + 8 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 8 &&? G "g_dig" + 8 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 57 ;;
     "$a" ::= G "g_dig" + 9 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 9 &&? G "g_dig" + 9 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 65 ;;
     "$a" ::= G "g_dig" + 10 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 10 &&? G "g_dig" + 10 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 66 ;;
     "$a" ::= G "g_dig" + 11 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 11 &&? G "g_dig" + 11 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 67 ;;
     "$a" ::= G "g_dig" + 12 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 12 &&? G "g_dig" + 12 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 68 ;;
     "$a" ::= G "g_dig" + 13 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 13 &&? G "g_dig" + 13 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 69 ;;
     "$a" ::= G "g_dig" + 14 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 14 &&? G "g_dig" + 14 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 70 ;;
     "$a" ::= G "g_dig" + 15 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 15 &&? G "g_dig" + 15 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [10] ;;
   (G "g_par" ::= G "ret_galloc" + 0 ;;
    G "g_par$b" ::= G "ret_galloc$b" ;;
    G "g_par$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_par" + 0 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 0 &&? G "g_par" + 0 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 50 ;;
    "$a" ::= G "g_par" + 1 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 1 &&? G "g_par" + 1 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 51 ;;
    "$a" ::= G "g_par" + 2 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 2 &&? G "g_par" + 2 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 52 ;;
    "$a" ::= G "g_par" + 3 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 3 &&? G "g_par" + 3 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 53 ;;
    "$a" ::= G "g_par" + 4 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 4 &&? G "g_par" + 4 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 54 ;;
    "$a" ::= G "g_par" + 5 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 5 &&? G "g_par" + 5 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 55 ;;
    "$a" ::= G "g_par" + 6 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 6 &&? G "g_par" + 6 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 56 ;;
    "$a" ::= G "g_par" + 7 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 7 &&? G "g_par" + 7 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 57 ;;
    "$a" ::= G "g_par" + 8 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 8 &&? G "g_par" + 8 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  (CALL "galloc" [48] ;;
   (G "g_mon" ::= G "ret_galloc" + 0 ;;
    G "g_mon$b" ::= G "ret_galloc$b" ;;
    G "g_mon$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 74 ;;
    "$a" ::= G "g_mon" + 0 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 0 &&? G "g_mon" + 0 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_mon" + 1 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 1 &&? G "g_mon" + 1 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 110 ;;
    "$a" ::= G "g_mon" + 2 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 2 &&? G "g_mon" + 2 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 3 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 3 &&? G "g_mon" + 3 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 70 ;;
    "$a" ::= G "g_mon" + 4 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 4 &&? G "g_mon" + 4 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 101 ;;
    "$a" ::= G "g_mon" + 5 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 5 &&? G "g_mon" + 5 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 98 ;;
    "$a" ::= G "g_mon" + 6 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 6 &&? G "g_mon" + 6 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 7 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 7 &&? G "g_mon" + 7 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 77 ;;
    "$a" ::= G "g_mon" + 8 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 8 &&? G "g_mon" + 8 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_mon" + 9 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 9 &&? G "g_mon" + 9 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 114 ;;
    "$a" ::= G "g_mon" + 10 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 10 &&? G "g_mon" + 10 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 11 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 11 &&? G "g_mon" + 11 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 65 ;;
    "$a" ::= G "g_mon" + 12 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 12 &&? G "g_mon" + 12 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 112 ;;
    "$a" ::= G "g_mon" + 13 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 13 &&? G "g_mon" + 13 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 114 ;;
    "$a" ::= G "g_mon" + 14 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 14 &&? G "g_mon" + 14 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 15 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 15 &&? G "g_mon" + 15 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 77 ;;
    "$a" ::= G "g_mon" + 16 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 16 &&? G "g_mon" + 16 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_mon" + 17 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 17 &&? G "g_mon" + 17 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 121 ;;
    "$a" ::= G "g_mon" + 18 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 18 &&? G "g_mon" + 18 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 19 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 19 &&? G "g_mon" + 19 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 74 ;;
    "$a" ::= G "g_mon" + 20 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 20 &&? G "g_mon" + 20 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 117 ;;
    "$a" ::= G "g_mon" + 21 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 21 &&? G "g_mon" + 21 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 110 ;;
    "$a" ::= G "g_mon" + 22 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 22 &&? G "g_mon" + 22 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 23 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 23 &&? G "g_mon" + 23 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 74 ;;
    "$a" ::= G "g_mon" + 24 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 24 &&? G "g_mon" + 24 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 117 ;;
    "$a" ::= G "g_mon" + 25 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 25 &&? G "g_mon" + 25 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 108 ;;
    "$a" ::= G "g_mon" + 26 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 26 &&? G "g_mon" + 26 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 27 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 27 &&? G "g_mon" + 27 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 65 ;;
    "$a" ::= G "g_mon" + 28 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 28 &&? G "g_mon" + 28 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 117 ;;
    "$a" ::= G "g_mon" + 29 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 29 &&? G "g_mon" + 29 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 103 ;;
    "$a" ::= G "g_mon" + 30 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 30 &&? G "g_mon" + 30 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 31 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 31 &&? G "g_mon" + 31 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 83 ;;
    "$a" ::= G "g_mon" + 32 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 32 &&? G "g_mon" + 32 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 101 ;;
    "$a" ::= G "g_mon" + 33 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 33 &&? G "g_mon" + 33 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 112 ;;
    "$a" ::= G "g_mon" + 34 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 34 &&? G "g_mon" + 34 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 35 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 35 &&? G "g_mon" + 35 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 79 ;;
    "$a" ::= G "g_mon" + 36 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 36 &&? G "g_mon" + 36 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 99 ;;
    "$a" ::= G "g_mon" + 37 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 37 &&? G "g_mon" + 37 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 116 ;;
    "$a" ::= G "g_mon" + 38 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 38 &&? G "g_mon" + 38 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 39 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 39 &&? G "g_mon" + 39 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 78 ;;
    "$a" ::= G "g_mon" + 40 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 40 &&? G "g_mon" + 40 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 111 ;;
    "$a" ::= G "g_mon" + 41 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 41 &&? G "g_mon" + 41 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 118 ;;
    "$a" ::= G "g_mon" + 42 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 42 &&? G "g_mon" + 42 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 43 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 43 &&? G "g_mon" + 43 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 68 ;;
    "$a" ::= G "g_mon" + 44 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 44 &&? G "g_mon" + 44 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 101 ;;
    "$a" ::= G "g_mon" + 45 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 45 &&? G "g_mon" + 45 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 99 ;;
    "$a" ::= G "g_mon" + 46 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 46 &&? G "g_mon" + 46 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_mon" + 47 ;;
    ASSERT (G "g_mon$b" <=? G "g_mon" + 47 &&? G "g_mon" + 47 + 1 <=? G "g_mon$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  (CALL "galloc" [7] ;;
   (G "g_zone" ::= G "ret_galloc" + 0 ;;
    G "g_zone$b" ::= G "ret_galloc$b" ;;
    G "g_zone$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 32 ;;
    "$a" ::= G "g_zone" + 0 ;;
    ASSERT (G "g_zone$b" <=? G "g_zone" + 0 &&? G "g_zone" + 0 + 1 <=? G "g_zone$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 43 ;;
    "$a" ::= G "g_zone" + 1 ;;
    ASSERT (G "g_zone$b" <=? G "g_zone" + 1 &&? G "g_zone" + 1 + 1 <=? G "g_zone$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_zone" + 2 ;;
    ASSERT (G "g_zone$b" <=? G "g_zone" + 2 &&? G "g_zone" + 2 + 1 <=? G "g_zone$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_zone" + 3 ;;
    ASSERT (G "g_zone$b" <=? G "g_zone" + 3 &&? G "g_zone" + 3 + 1 <=? G "g_zone$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_zone" + 4 ;;
    ASSERT (G "g_zone$b" <=? G "g_zone" + 4 &&? G "g_zone" + 4 + 1 <=? G "g_zone$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_zone" + 5 ;;
    ASSERT (G "g_zone$b" <=? G "g_zone" + 5 &&? G "g_zone" + 5 + 1 <=? G "g_zone$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" <? 7) (
    G "h_short" ::= 1) (
    CALL "malloc" [8] ;;
    (G "h_s" ::= G "ret_malloc" + 0 ;;
     G "h_s$b" ::= G "ret_malloc$b" ;;
     G "h_s$e" ::= G "ret_malloc$e") ;;
    CALL "mk_stars" [29] ;;
    (G "h_d" ::= G "ret_mk_stars" + 0 ;;
     G "h_d$b" ::= G "ret_mk_stars$b" ;;
     G "h_d$e" ::= G "ret_mk_stars$e") ;;
    IF (G "h_s" ==? 0 ||? G "h_d" ==? 0) (
      G "h_nomem" ::= 1) (
      ("$a" ::= G "$in" + 0 ;;
       ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 2 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= G "h_s" + 0 ;;
       ASSERT (G "h_s$b" <=? G "h_s" + 0 &&? G "h_s" + 0 + 2 <=? G "h_s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("$a" ::= G "$in" + 2 ;;
       ASSERT (G "$in$b" <=? G "$in" + 2 &&? G "$in" + 2 + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= G "h_s" + 2 ;;
       ASSERT (G "h_s$b" <=? G "h_s" + 2 &&? G "h_s" + 2 + 1 <=? G "h_s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= G "$in" + 3 ;;
       ASSERT (G "$in$b" <=? G "$in" + 3 &&? G "$in" + 3 + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= G "h_s" + 3 ;;
       ASSERT (G "h_s$b" <=? G "h_s" + 3 &&? G "h_s" + 3 + 1 <=? G "h_s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= G "$in" + 4 ;;
       ASSERT (G "$in$b" <=? G "$in" + 4 &&? G "$in" + 4 + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= G "h_s" + 4 ;;
       ASSERT (G "h_s$b" <=? G "h_s" + 4 &&? G "h_s" + 4 + 1 <=? G "h_s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= G "$in" + 5 ;;
       ASSERT (G "$in$b" <=? G "$in" + 5 &&? G "$in" + 5 + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= G "h_s" + 5 ;;
       ASSERT (G "h_s$b" <=? G "h_s" + 5 &&? G "h_s" + 5 + 1 <=? G "h_s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= G "$in" + 6 ;;
       ASSERT (G "$in$b" <=? G "$in" + 6 &&? G "$in" + 6 + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= G "h_s" + 6 ;;
       ASSERT (G "h_s$b" <=? G "h_s" + 6 &&? G "h_s" + 6 + 1 <=? G "h_s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      CALL "date_str" [G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_s" + 0, G "h_s$b", G "h_s$e"] ;;
      G "h_r" ::= G "ret_date_str"))

def date_strBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (WHEN (V "o" ==? 0) (
     G "ret_date_str" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "t" + 0 ;;
    ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 2 <=? V "t$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "bad" ::= 0 ;;
   IF (V "x" >? 9999) (
     "bad" ::= 1) (
     ("$a" ::= V "t" + 2 ;;
      ASSERT (V "t$b" <=? V "t" + 2 &&? V "t" + 2 + 1 <=? V "t$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 0) (
       "bad" ::= 1) (
       ("$a" ::= V "t" + 2 ;;
        ASSERT (V "t$b" <=? V "t" + 2 &&? V "t" + 2 + 1 <=? V "t$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "x" >? 12) (
         "bad" ::= 1) (
         ("$a" ::= V "t" + 3 ;;
          ASSERT (V "t$b" <=? V "t" + 3 &&? V "t" + 3 + 1 <=? V "t$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "x" ==? 0) (
           "bad" ::= 1) (
           ("$a" ::= V "t" + 3 ;;
            ASSERT (V "t$b" <=? V "t" + 3 &&? V "t" + 3 + 1 <=? V "t$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           IF (V "x" >? 31) (
             "bad" ::= 1) (
             ("$a" ::= V "t" + 4 ;;
              ASSERT (V "t$b" <=? V "t" + 4 &&? V "t" + 4 + 1 <=? V "t$e") ;;
              "x" ::= A "mem" (V "$a") + 256 * 0) ;;
             IF (V "x" >? 23) (
               "bad" ::= 1) (
               ("$a" ::= V "t" + 5 ;;
                ASSERT (V "t$b" <=? V "t" + 5 &&? V "t" + 5 + 1 <=? V "t$e") ;;
                "x" ::= A "mem" (V "$a") + 256 * 0) ;;
               IF (V "x" >? 59) (
                 "bad" ::= 1) (
                 ("$a" ::= V "t" + 6 ;;
                  ASSERT (V "t$b" <=? V "t" + 6 &&? V "t" + 6 + 1 <=? V "t$e") ;;
                  "x" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "x" >? 60) ("bad" ::= 1)))))))) ;;
   WHEN (V "bad" ==? 1) (
     G "ret_date_str" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "pos" ::= 0 ;;
   CALL "alloca" [5] ;;
   ("nb" ::= G "ret_alloca" + 0 ;;
    "nb$b" ::= G "ret_alloca$b" ;;
    "nb$e" ::= G "ret_alloca$e") ;;
   CALL "memset" [V "nb" + 0, V "nb$b", V "nb$e", 0, 5] ;;
   ("$a" ::= V "t" + 3 ;;
    ASSERT (V "t$b" <=? V "t" + 3 &&? V "t" + 3 + 1 <=? V "t$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   (CALL "num_str" [V "nb" + 0, V "nb$b", V "nb$e", V "nb" + 5, V "nb$b", V "nb$e", 1, V "x"] ;;
    CALL "cat_cap" [V "o" + 0, V "o$b", V "o$e", 29, V "pos", G "ret_num_str", G "ret_num_str$b", G "ret_num_str$e"] ;;
    "pos" ::= G "ret_cat_cap") ;;
   WHEN (V "pos" <? 28) (
     ("$v" ::= 32 ;;
      "$a" ::= V "o" + V "pos" ;;
      ASSERT (V "o$b" <=? V "o" + V "pos" &&? V "o" + V "pos" + 1 <=? V "o$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "pos" ::= V "pos" + 1) ;;
   ("$a" ::= V "t" + 2 ;;
    ASSERT (V "t$b" <=? V "t" + 2 &&? V "t" + 2 + 1 <=? V "t$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   (CALL "cat_cap" [V "o" + 0, V "o$b", V "o$e", 29, V "pos", G "g_mon" + 4 * (V "x" - 1), G "g_mon$b", G "g_mon$e"] ;;
    "pos" ::= G "ret_cat_cap") ;;
   WHEN (V "pos" <? 28) (
     ("$v" ::= 32 ;;
      "$a" ::= V "o" + V "pos" ;;
      ASSERT (V "o$b" <=? V "o" + V "pos" &&? V "o" + V "pos" + 1 <=? V "o$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "pos" ::= V "pos" + 1) ;;
   ("$a" ::= V "t" + 0 ;;
    ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 2 <=? V "t$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   (CALL "num_str" [V "nb" + 0, V "nb$b", V "nb$e", V "nb" + 5, V "nb$b", V "nb$e", 1, V "x"] ;;
    CALL "cat_cap" [V "o" + 0, V "o$b", V "o$e", 29, V "pos", G "ret_num_str", G "ret_num_str$b", G "ret_num_str$e"] ;;
    "pos" ::= G "ret_cat_cap") ;;
   WHEN (V "pos" <? 28) (
     ("$v" ::= 32 ;;
      "$a" ::= V "o" + V "pos" ;;
      ASSERT (V "o$b" <=? V "o" + V "pos" &&? V "o" + V "pos" + 1 <=? V "o$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "pos" ::= V "pos" + 1) ;;
   ("$a" ::= V "t" + 4 ;;
    ASSERT (V "t$b" <=? V "t" + 4 &&? V "t" + 4 + 1 <=? V "t$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   (CALL "num_str" [V "nb" + 0, V "nb$b", V "nb$e", V "nb" + 5, V "nb$b", V "nb$e", 2, V "x"] ;;
    CALL "cat_cap" [V "o" + 0, V "o$b", V "o$e", 29, V "pos", G "ret_num_str", G "ret_num_str$b", G "ret_num_str$e"] ;;
    "pos" ::= G "ret_cat_cap") ;;
   WHEN (V "pos" <? 28) (
     ("$v" ::= 58 ;;
      "$a" ::= V "o" + V "pos" ;;
      ASSERT (V "o$b" <=? V "o" + V "pos" &&? V "o" + V "pos" + 1 <=? V "o$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "pos" ::= V "pos" + 1) ;;
   ("$a" ::= V "t" + 5 ;;
    ASSERT (V "t$b" <=? V "t" + 5 &&? V "t" + 5 + 1 <=? V "t$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   (CALL "num_str" [V "nb" + 0, V "nb$b", V "nb$e", V "nb" + 5, V "nb$b", V "nb$e", 2, V "x"] ;;
    CALL "cat_cap" [V "o" + 0, V "o$b", V "o$e", 29, V "pos", G "ret_num_str", G "ret_num_str$b", G "ret_num_str$e"] ;;
    "pos" ::= G "ret_cat_cap") ;;
   WHEN (V "pos" <? 28) (
     ("$v" ::= 58 ;;
      "$a" ::= V "o" + V "pos" ;;
      ASSERT (V "o$b" <=? V "o" + V "pos" &&? V "o" + V "pos" + 1 <=? V "o$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "pos" ::= V "pos" + 1) ;;
   ("$a" ::= V "t" + 6 ;;
    ASSERT (V "t$b" <=? V "t" + 6 &&? V "t" + 6 + 1 <=? V "t$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   (CALL "num_str" [V "nb" + 0, V "nb$b", V "nb$e", V "nb" + 5, V "nb$b", V "nb$e", 2, V "x"] ;;
    CALL "cat_cap" [V "o" + 0, V "o$b", V "o$e", 29, V "pos", G "ret_num_str", G "ret_num_str$b", G "ret_num_str$e"] ;;
    "pos" ::= G "ret_cat_cap") ;;
   (CALL "cat_cap" [V "o" + 0, V "o$b", V "o$e", 29, V "pos", G "g_zone" + 0, G "g_zone$b", G "g_zone$e"] ;;
    "pos" ::= G "ret_cat_cap") ;;
   G "ret_date_str" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def cat_capBody : Cmd :=
  WHEN (V "b" !=? 0 &&? V "pos" <? V "size") (
    WHEN (V "s" !=? 0) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHILE (V "x" !=? 0 &&? V "pos" <? BV.sub 64 (V "size") 1) (
        ("$a" ::= V "s" + 0 ;;
         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= V "x" ;;
         "$a" ::= V "b" + V "pos" ;;
         ASSERT (V "b$b" <=? V "b" + V "pos" &&? V "b" + V "pos" + 1 <=? V "b$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "pos" ::= V "pos" + 1 ;;
        ("s" ::= V "s" + 1 ;;
         "s$b" ::= V "s$b" ;;
         "s$e" ::= V "s$e") ;;
        "$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0)) ;;
    "$v" ::= 0 ;;
    "$a" ::= V "b" + V "pos" ;;
    ASSERT (V "b$b" <=? V "b" + V "pos" &&? V "b" + V "pos" + 1 <=? V "b$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  G "ret_cat_cap" ::= V "pos" ;;
  RET

def num_strBody : Cmd :=
  "cnt" ::= 0 ;;
  "mc" ::= 1 ;;
  "out" ::= 0 ;;
  ("e" ::= V "e" + -1 ;;
   "e$b" ::= V "e$b" ;;
   "e$e" ::= V "e$e") ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  WHILE (V "st" <? V "e" &&? (V "v" !=? 0 ||? V "cnt" <? V "mc")) (
    IF (V "fmt" ==? 5) (
      "mc" ::= 5 ;;
      WHEN (V "out" !=? 0 ||? BV.urem 64 (V "v") 10 !=? 0) (
        (("e" ::= V "e" + -1 ;;
          "e$b" ::= V "e$b" ;;
          "e$e" ::= V "e$e") ;;
         ("$a" ::= G "g_dig" + BV.urem 64 (V "v") 10 ;;
          ASSERT (G "g_dig$b" <=? G "g_dig" + BV.urem 64 (V "v") 10 &&? G "g_dig" + BV.urem 64 (V "v") 10 + 1 <=? G "g_dig$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         "$v" ::= V "x" ;;
         "$a" ::= V "e" + 0 ;;
         ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "out" ::= 1) ;;
      "v" ::= BV.udiv 64 (V "v") 10) (
      IF (V "fmt" ==? 2 ||? V "fmt" ==? 1) (
        WHEN (V "fmt" ==? 2) ("mc" ::= 2) ;;
        (("e" ::= V "e" + -1 ;;
          "e$b" ::= V "e$b" ;;
          "e$e" ::= V "e$e") ;;
         ("$a" ::= G "g_dig" + BV.urem 64 (V "v") 10 ;;
          ASSERT (G "g_dig$b" <=? G "g_dig" + BV.urem 64 (V "v") 10 &&? G "g_dig" + BV.urem 64 (V "v") 10 + 1 <=? G "g_dig$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         "$v" ::= V "x" ;;
         "$a" ::= V "e" + 0 ;;
         ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "v" ::= BV.udiv 64 (V "v") 10) (
        IF (V "fmt" ==? 4 ||? V "fmt" ==? 3) (
          WHEN (V "fmt" ==? 4) ("mc" ::= 2) ;;
          (("e" ::= V "e" + -1 ;;
            "e$b" ::= V "e$b" ;;
            "e$e" ::= V "e$e") ;;
           ("$a" ::= G "g_dig" + BV.band 64 (V "v") 15 ;;
            ASSERT (G "g_dig$b" <=? G "g_dig" + BV.band 64 (V "v") 15 &&? G "g_dig" + BV.band 64 (V "v") 15 + 1 <=? G "g_dig$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           "$v" ::= V "x" ;;
           "$a" ::= V "e" + 0 ;;
           ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "v" ::= BV.lshr 64 (V "v") 4) (
          "v" ::= 0))) ;;
    "cnt" ::= V "cnt" + 1 ;;
    WHEN (V "fmt" ==? 5 &&? V "cnt" ==? 5 &&? V "st" <? V "e") (
      IF (V "out" !=? 0) (
        ("e" ::= V "e" + -1 ;;
         "e$b" ::= V "e$b" ;;
         "e$e" ::= V "e$e") ;;
        "$v" ::= 46 ;;
        "$a" ::= V "e" + 0 ;;
        ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        WHEN (V "v" ==? 0) (
          ("e" ::= V "e" + -1 ;;
           "e$b" ::= V "e$b" ;;
           "e$e" ::= V "e$e") ;;
          "$v" ::= 48 ;;
          "$a" ::= V "e" + 0 ;;
          ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP)))) ;;
  (G "ret_num_str" ::= V "e" + 0 ;;
   G "ret_num_str$b" ::= V "e$b" ;;
   G "ret_num_str$e" ::= V "e$e") ;;
  RET

def mk_starsBody : Cmd :=
  CALL "malloc" [V "size"] ;;
  ("b" ::= G "ret_malloc" + 0 ;;
   "b$b" ::= G "ret_malloc$b" ;;
   "b$e" ::= G "ret_malloc$e") ;;
  WHEN (V "b" ==? 0) (
    (G "ret_mk_stars" ::= 0 ;;
     G "ret_mk_stars$b" ::= 0 ;;
     G "ret_mk_stars$e" ::= 0) ;;
    RET) ;;
  CALL "memset" [V "b" + 0, V "b$b", V "b$e", 42, V "size"] ;;
  (G "ret_mk_stars" ::= V "b" + 0 ;;
   G "ret_mk_stars$b" ::= V "b$b" ;;
   G "ret_mk_stars$e" ::= V "b$e") ;;
  RET

/-- Formatting a date and time as text, "D Mon YYYY HH:MM:SS +0000"
(`date_str`), from a record of a 16-bit year then month, day, hour, minute,
second bytes; 0 when a field is out of range (year above 9999, month not 1 to
12, day not 1 to 31, hour above 23, minute above 59, second above 60). The
month names are a constant 48-byte table (four bytes each, 0-terminated) and
the zone suffix a constant string, global objects the harness fills. The
harness: the record from `in[0..6]`, an output of 29 bytes (all 0x2a). The
result and the 29 bytes are printed. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_cat_cap" : GVar), ("ret_num_str" : GVar), ("ret_num_str$b" : GVar), ("ret_num_str$e" : GVar), ("g_dig" : GVar), ("g_dig$b" : GVar), ("g_dig$e" : GVar), ("g_par" : GVar), ("g_par$b" : GVar), ("g_par$e" : GVar), ("ret_mk_str" : GVar), ("ret_mk_str$b" : GVar), ("ret_mk_str$e" : GVar), ("ret_mk_stars" : GVar), ("ret_mk_stars$b" : GVar), ("ret_mk_stars$e" : GVar), ("ret_mk_ctx" : GVar), ("ret_mk_ctx$b" : GVar), ("ret_mk_ctx$e" : GVar), ("ret_mk_t8" : GVar), ("ret_mk_t8$b" : GVar), ("ret_mk_t8$e" : GVar), ("ret_mk_t16" : GVar), ("ret_mk_t16$b" : GVar), ("ret_mk_t16$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_ta" : GVar), ("h_ta$b" : GVar), ("h_ta$e" : GVar), ("h_tb" : GVar), ("h_tb$b" : GVar), ("h_tb$e" : GVar), ("h_tc" : GVar), ("h_tc$b" : GVar), ("h_tc$e" : GVar), ("h_td" : GVar), ("h_td$b" : GVar), ("h_td$e" : GVar), ("h_te" : GVar), ("h_te$b" : GVar), ("h_te$e" : GVar), ("h_tf" : GVar), ("h_tf$b" : GVar), ("h_tf$e" : GVar), ("h_sh" : GVar), ("g_jmp" : GVar), ("g_mon" : GVar), ("g_mon$b" : GVar), ("g_mon$e" : GVar), ("g_zone" : GVar), ("g_zone$b" : GVar), ("g_zone$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("ret_date_str" : GVar)]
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
    (("main", proc [] ["x", "$a", "$v"] mainBody) : PName × Proc),
    (("date_str", proc ["o", "o$b", "o$e", "t", "t$b", "t$e"] ["nb", "nb$b", "nb$e", "pos", "x", "bad", "$a", "$v", "$sp"] date_strBody) : PName × Proc),
    (("cat_cap", proc ["b", "b$b", "b$e", "size", "pos", "s", "s$b", "s$e"] ["x", "$a", "$v"] cat_capBody) : PName × Proc),
    (("num_str", proc ["st", "st$b", "st$e", "e", "e$b", "e$e", "fmt", "v"] ["cnt", "mc", "out", "x", "$a", "$v"] num_strBody) : PName × Proc),
    (("mk_stars", proc ["size"] ["b", "b$b", "b$e", "$a", "$v"] mk_starsBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T4062
