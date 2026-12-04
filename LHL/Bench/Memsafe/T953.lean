/-
  memsafe benchmark `memsafe_953`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T953Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND LicenseRef-libb64-public-domain
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T953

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
   (G "g_alpha" ::= G "ret_galloc" + 0 ;;
    G "g_alpha$b" ::= G "ret_galloc$b" ;;
    G "g_alpha$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 65 ;;
    "$a" ::= G "g_alpha" + 0 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 0 &&? G "g_alpha" + 0 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 66 ;;
    "$a" ::= G "g_alpha" + 1 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 1 &&? G "g_alpha" + 1 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 67 ;;
    "$a" ::= G "g_alpha" + 2 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 2 &&? G "g_alpha" + 2 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 68 ;;
    "$a" ::= G "g_alpha" + 3 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 3 &&? G "g_alpha" + 3 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 69 ;;
    "$a" ::= G "g_alpha" + 4 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 4 &&? G "g_alpha" + 4 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 70 ;;
    "$a" ::= G "g_alpha" + 5 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 5 &&? G "g_alpha" + 5 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 71 ;;
    "$a" ::= G "g_alpha" + 6 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 6 &&? G "g_alpha" + 6 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 72 ;;
    "$a" ::= G "g_alpha" + 7 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 7 &&? G "g_alpha" + 7 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 73 ;;
    "$a" ::= G "g_alpha" + 8 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 8 &&? G "g_alpha" + 8 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 74 ;;
    "$a" ::= G "g_alpha" + 9 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 9 &&? G "g_alpha" + 9 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 75 ;;
    "$a" ::= G "g_alpha" + 10 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 10 &&? G "g_alpha" + 10 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 76 ;;
    "$a" ::= G "g_alpha" + 11 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 11 &&? G "g_alpha" + 11 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 77 ;;
    "$a" ::= G "g_alpha" + 12 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 12 &&? G "g_alpha" + 12 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 78 ;;
    "$a" ::= G "g_alpha" + 13 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 13 &&? G "g_alpha" + 13 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 79 ;;
    "$a" ::= G "g_alpha" + 14 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 14 &&? G "g_alpha" + 14 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 80 ;;
    "$a" ::= G "g_alpha" + 15 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 15 &&? G "g_alpha" + 15 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 81 ;;
    "$a" ::= G "g_alpha" + 16 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 16 &&? G "g_alpha" + 16 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 82 ;;
    "$a" ::= G "g_alpha" + 17 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 17 &&? G "g_alpha" + 17 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 83 ;;
    "$a" ::= G "g_alpha" + 18 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 18 &&? G "g_alpha" + 18 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 84 ;;
    "$a" ::= G "g_alpha" + 19 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 19 &&? G "g_alpha" + 19 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 85 ;;
    "$a" ::= G "g_alpha" + 20 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 20 &&? G "g_alpha" + 20 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 86 ;;
    "$a" ::= G "g_alpha" + 21 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 21 &&? G "g_alpha" + 21 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 87 ;;
    "$a" ::= G "g_alpha" + 22 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 22 &&? G "g_alpha" + 22 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 88 ;;
    "$a" ::= G "g_alpha" + 23 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 23 &&? G "g_alpha" + 23 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 89 ;;
    "$a" ::= G "g_alpha" + 24 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 24 &&? G "g_alpha" + 24 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 90 ;;
    "$a" ::= G "g_alpha" + 25 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 25 &&? G "g_alpha" + 25 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_alpha" + 26 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 26 &&? G "g_alpha" + 26 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 98 ;;
    "$a" ::= G "g_alpha" + 27 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 27 &&? G "g_alpha" + 27 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 99 ;;
    "$a" ::= G "g_alpha" + 28 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 28 &&? G "g_alpha" + 28 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 100 ;;
    "$a" ::= G "g_alpha" + 29 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 29 &&? G "g_alpha" + 29 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 101 ;;
    "$a" ::= G "g_alpha" + 30 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 30 &&? G "g_alpha" + 30 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 102 ;;
    "$a" ::= G "g_alpha" + 31 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 31 &&? G "g_alpha" + 31 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 103 ;;
    "$a" ::= G "g_alpha" + 32 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 32 &&? G "g_alpha" + 32 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 104 ;;
    "$a" ::= G "g_alpha" + 33 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 33 &&? G "g_alpha" + 33 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 105 ;;
    "$a" ::= G "g_alpha" + 34 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 34 &&? G "g_alpha" + 34 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 106 ;;
    "$a" ::= G "g_alpha" + 35 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 35 &&? G "g_alpha" + 35 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 107 ;;
    "$a" ::= G "g_alpha" + 36 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 36 &&? G "g_alpha" + 36 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 108 ;;
    "$a" ::= G "g_alpha" + 37 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 37 &&? G "g_alpha" + 37 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 109 ;;
    "$a" ::= G "g_alpha" + 38 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 38 &&? G "g_alpha" + 38 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 110 ;;
    "$a" ::= G "g_alpha" + 39 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 39 &&? G "g_alpha" + 39 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 111 ;;
    "$a" ::= G "g_alpha" + 40 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 40 &&? G "g_alpha" + 40 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 112 ;;
    "$a" ::= G "g_alpha" + 41 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 41 &&? G "g_alpha" + 41 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 113 ;;
    "$a" ::= G "g_alpha" + 42 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 42 &&? G "g_alpha" + 42 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 114 ;;
    "$a" ::= G "g_alpha" + 43 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 43 &&? G "g_alpha" + 43 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 115 ;;
    "$a" ::= G "g_alpha" + 44 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 44 &&? G "g_alpha" + 44 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 116 ;;
    "$a" ::= G "g_alpha" + 45 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 45 &&? G "g_alpha" + 45 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 117 ;;
    "$a" ::= G "g_alpha" + 46 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 46 &&? G "g_alpha" + 46 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 118 ;;
    "$a" ::= G "g_alpha" + 47 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 47 &&? G "g_alpha" + 47 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 119 ;;
    "$a" ::= G "g_alpha" + 48 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 48 &&? G "g_alpha" + 48 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 120 ;;
    "$a" ::= G "g_alpha" + 49 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 49 &&? G "g_alpha" + 49 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 121 ;;
    "$a" ::= G "g_alpha" + 50 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 50 &&? G "g_alpha" + 50 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 122 ;;
    "$a" ::= G "g_alpha" + 51 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 51 &&? G "g_alpha" + 51 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_alpha" + 52 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 52 &&? G "g_alpha" + 52 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_alpha" + 53 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 53 &&? G "g_alpha" + 53 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 50 ;;
    "$a" ::= G "g_alpha" + 54 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 54 &&? G "g_alpha" + 54 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 51 ;;
    "$a" ::= G "g_alpha" + 55 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 55 &&? G "g_alpha" + 55 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 52 ;;
    "$a" ::= G "g_alpha" + 56 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 56 &&? G "g_alpha" + 56 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 53 ;;
    "$a" ::= G "g_alpha" + 57 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 57 &&? G "g_alpha" + 57 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 54 ;;
    "$a" ::= G "g_alpha" + 58 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 58 &&? G "g_alpha" + 58 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 55 ;;
    "$a" ::= G "g_alpha" + 59 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 59 &&? G "g_alpha" + 59 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 56 ;;
    "$a" ::= G "g_alpha" + 60 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 60 &&? G "g_alpha" + 60 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 57 ;;
    "$a" ::= G "g_alpha" + 61 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 61 &&? G "g_alpha" + 61 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 43 ;;
    "$a" ::= G "g_alpha" + 62 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 62 &&? G "g_alpha" + 62 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 47 ;;
    "$a" ::= G "g_alpha" + 63 ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + 63 &&? G "g_alpha" + 63 + 1 <=? G "g_alpha$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  CALL "malloc" [32] ;;
  (G "h_st" ::= G "ret_malloc" + 0 ;;
   G "h_st$b" ::= G "ret_malloc$b" ;;
   G "h_st$e" ::= G "ret_malloc$e") ;;
  CALL "malloc" [100] ;;
  (G "h_in" ::= G "ret_malloc" + 0 ;;
   G "h_in$b" ::= G "ret_malloc$b" ;;
   G "h_in$e" ::= G "ret_malloc$e") ;;
  CALL "malloc" [200] ;;
  (G "h_out" ::= G "ret_malloc" + 0 ;;
   G "h_out$b" ::= G "ret_malloc$b" ;;
   G "h_out$e" ::= G "ret_malloc$e") ;;
  CALL "malloc" [BV.add 64 (BV.mul 64 2 (G "$n")) 8] ;;
  (G "h_log" ::= G "ret_malloc" + 0 ;;
   G "h_log$b" ::= G "ret_malloc$b" ;;
   G "h_log$e" ::= G "ret_malloc$e") ;;
  IF (G "h_log" ==? 0) (
    G "h_nomem" ::= 1) (
    G "h_pos" ::= 0 ;;
    G "h_total" ::= 0 ;;
    CALL "writer_reset" [G "h_st" + 0, G "h_st$b", G "h_st$e"] ;;
    ("$v" ::= 72 ;;
     "$a" ::= G "h_st" + 8 ;;
     ASSERT (G "h_st$b" <=? G "h_st" + 8 &&? G "h_st" + 8 + 8 <=? G "h_st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    G "h_go" ::= 1 ;;
    WHILE (G "h_go" ==? 1) (
      IF (BV.sub 64 (G "$n") (G "h_pos") <? 100) (
        G "h_cnt" ::= BV.sub 64 (G "$n") (G "h_pos")) (
        G "h_cnt" ::= 100) ;;
      IF (G "h_cnt" ==? 0) (
        G "h_go" ::= 0) (
        CALL "memcpy" [G "h_in" + 0, G "h_in$b", G "h_in$e", G "$in" + G "h_pos", G "$in$b", G "$in$e", G "h_cnt"] ;;
        G "h_pos" ::= BV.add 64 (G "h_pos") (G "h_cnt") ;;
        CALL "write_symbols" [G "h_in" + 0, G "h_in$b", G "h_in$e", G "h_cnt", G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_st" + 0, G "h_st$b", G "h_st$e"] ;;
        G "h_cnt" ::= G "ret_write_symbols" ;;
        CALL "memcpy" [G "h_log" + G "h_total", G "h_log$b", G "h_log$e", G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_cnt"] ;;
        G "h_total" ::= BV.add 64 (G "h_total") (G "h_cnt"))) ;;
    CALL "write_end" [G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_st" + 0, G "h_st$b", G "h_st$e"] ;;
    G "h_cnt" ::= G "ret_write_end" ;;
    CALL "memcpy" [G "h_log" + G "h_total", G "h_log$b", G "h_log$e", G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_cnt"] ;;
    G "h_total" ::= BV.add 64 (G "h_total") (G "h_cnt"))

def writer_resetBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "st" + 24 ;;
   ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 1 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "st" + 8 ;;
  ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def text_boundBody : Cmd :=
  "cap" ::= 0 ;;
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "width" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "cap" ::= BV.compl 64 (V "cap") ;;
  "need" ::= BV.udiv 64 (BV.add 64 (V "k") 2) 3 ;;
  WHEN (BV.udiv 64 (V "cap") 4 <? V "need") (
    G "ret_text_bound" ::= 0 ;;
    RET) ;;
  "need" ::= BV.mul 64 (V "need") 4 ;;
  IF (V "need" !=? 0 &&? V "width" !=? 0) (
    "nl" ::= BV.add 64 (BV.udiv 64 (BV.sub 64 (V "need") 1) (V "width")) 1 ;;
    "cap" ::= BV.sub 64 (V "cap") (V "need") ;;
    IF (V "nl" <? V "cap") (
      G "ret_text_bound" ::= BV.add 64 (V "nl") (V "need") ;;
      RET) (
      G "ret_text_bound" ::= 0 ;;
      RET)) (
    G "ret_text_bound" ::= V "need" ;;
    RET)

def sym_charBody : Cmd :=
  WHEN (V "v" >? 63) (
    G "ret_sym_char" ::= 61 ;;
    RET) ;;
  (("$a" ::= G "g_alpha" + V "v" ;;
    ASSERT (G "g_alpha$b" <=? G "g_alpha" + V "v" &&? G "g_alpha" + V "v" + 1 <=? G "g_alpha$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
  G "ret_sym_char" ::= V "x" ;;
  RET

def write_symbolsBody : Cmd :=
  ("sp" ::= V "src" + 0 ;;
   "sp$b" ::= V "src$b" ;;
   "sp$e" ::= V "src$e") ;;
  ("se" ::= V "src" + V "src_len" ;;
   "se$b" ::= V "src$b" ;;
   "se$e" ::= V "src$e") ;;
  ("cp" ::= V "dst" + 0 ;;
   "cp$b" ::= V "dst$b" ;;
   "cp$e" ::= V "dst$e") ;;
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "width" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  (("$a" ::= V "st" + 24 ;;
    ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 1 <=? V "st$e") ;;
    "pend" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "pend" >=? 128) ("pend" ::= V "pend" - 256)) ;;
  ("$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
   "ph" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "ph" ==? 0) (
      WHEN (V "sp" ==? V "se") (
        ("$v" ::= V "pend" ;;
         "$a" ::= V "st" + 24 ;;
         ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 1 <=? V "st$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 0 ;;
         "$a" ::= V "st" + 16 ;;
         ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        G "ret_write_symbols" ::= V "cp" - V "dst" ;;
        RET) ;;
      (WHEN (V "width" !=? 0) (
         ("$a" ::= V "st" + 0 ;;
          ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
          "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         WHEN (V "width" <=? V "cnt") (
           ("$v" ::= 10 ;;
            "$a" ::= V "cp" + 0 ;;
            ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           ("cp" ::= V "cp" + 1 ;;
            "cp$b" ::= V "cp$b" ;;
            "cp$e" ::= V "cp$e") ;;
           "$v" ::= 0 ;;
           "$a" ::= V "st" + 0 ;;
           ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP)) ;;
       ("$a" ::= V "st" + 0 ;;
        ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
        "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       "$v" ::= BV.add 64 (V "cnt") 1 ;;
       "$a" ::= V "st" + 0 ;;
       ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      (("$a" ::= V "sp" + 0 ;;
        ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
        "frag" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "frag" >=? 128) ("frag" ::= V "frag" - 256)) ;;
      ("sp" ::= V "sp" + 1 ;;
       "sp$b" ::= V "sp$b" ;;
       "sp$e" ::= V "sp$e") ;;
      "pend" ::= BV.lshr 32 (BV.band 32 (V "frag") 252) 2 ;;
      (CALL "sym_char" [V "pend"] ;;
       ("$v" ::= G "ret_sym_char" ;;
        "$a" ::= V "cp" + 0 ;;
        ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "cp" ::= V "cp" + 1 ;;
       "cp$b" ::= V "cp$b" ;;
       "cp$e" ::= V "cp$e") ;;
      "pend" ::= BV.shl 32 (BV.band 32 (V "frag") 3) 4 ;;
      "ph" ::= 1) (
      IF (V "ph" ==? 1) (
        WHEN (V "sp" ==? V "se") (
          ("$v" ::= V "pend" ;;
           "$a" ::= V "st" + 24 ;;
           ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 1 <=? V "st$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= 1 ;;
           "$a" ::= V "st" + 16 ;;
           ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          G "ret_write_symbols" ::= V "cp" - V "dst" ;;
          RET) ;;
        (WHEN (V "width" !=? 0) (
           ("$a" ::= V "st" + 0 ;;
            ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
            "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           WHEN (V "width" <=? V "cnt") (
             ("$v" ::= 10 ;;
              "$a" ::= V "cp" + 0 ;;
              ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             ("cp" ::= V "cp" + 1 ;;
              "cp$b" ::= V "cp$b" ;;
              "cp$e" ::= V "cp$e") ;;
             "$v" ::= 0 ;;
             "$a" ::= V "st" + 0 ;;
             ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP)) ;;
         ("$a" ::= V "st" + 0 ;;
          ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
          "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         "$v" ::= BV.add 64 (V "cnt") 1 ;;
         "$a" ::= V "st" + 0 ;;
         ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        (("$a" ::= V "sp" + 0 ;;
          ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
          "frag" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "frag" >=? 128) ("frag" ::= V "frag" - 256)) ;;
        ("sp" ::= V "sp" + 1 ;;
         "sp$b" ::= V "sp$b" ;;
         "sp$e" ::= V "sp$e") ;;
        "pend" ::= BV.bor 32 (V "pend") (BV.lshr 32 (BV.band 32 (V "frag") 240) 4) ;;
        (CALL "sym_char" [V "pend"] ;;
         ("$v" ::= G "ret_sym_char" ;;
          "$a" ::= V "cp" + 0 ;;
          ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "cp" ::= V "cp" + 1 ;;
         "cp$b" ::= V "cp$b" ;;
         "cp$e" ::= V "cp$e") ;;
        "pend" ::= BV.shl 32 (BV.band 32 (V "frag") 15) 2 ;;
        "ph" ::= 2) (
        IF (V "ph" ==? 2) (
          WHEN (V "sp" ==? V "se") (
            ("$v" ::= V "pend" ;;
             "$a" ::= V "st" + 24 ;;
             ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 1 <=? V "st$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 2 ;;
             "$a" ::= V "st" + 16 ;;
             ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            G "ret_write_symbols" ::= V "cp" - V "dst" ;;
            RET) ;;
          (WHEN (V "width" !=? 0) (
             ("$a" ::= V "st" + 0 ;;
              ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
              "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
             WHEN (V "width" <=? V "cnt") (
               ("$v" ::= 10 ;;
                "$a" ::= V "cp" + 0 ;;
                ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               ("cp" ::= V "cp" + 1 ;;
                "cp$b" ::= V "cp$b" ;;
                "cp$e" ::= V "cp$e") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "st" + 0 ;;
               ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP)) ;;
           ("$a" ::= V "st" + 0 ;;
            ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
            "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           "$v" ::= BV.add 64 (V "cnt") 1 ;;
           "$a" ::= V "st" + 0 ;;
           ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          (("$a" ::= V "sp" + 0 ;;
            ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
            "frag" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "frag" >=? 128) ("frag" ::= V "frag" - 256)) ;;
          ("sp" ::= V "sp" + 1 ;;
           "sp$b" ::= V "sp$b" ;;
           "sp$e" ::= V "sp$e") ;;
          "pend" ::= BV.bor 32 (V "pend") (BV.lshr 32 (BV.band 32 (V "frag") 192) 6) ;;
          (CALL "sym_char" [V "pend"] ;;
           ("$v" ::= G "ret_sym_char" ;;
            "$a" ::= V "cp" + 0 ;;
            ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "cp" ::= V "cp" + 1 ;;
           "cp$b" ::= V "cp$b" ;;
           "cp$e" ::= V "cp$e") ;;
          (WHEN (V "width" !=? 0) (
             ("$a" ::= V "st" + 0 ;;
              ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
              "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
             WHEN (V "width" <=? V "cnt") (
               ("$v" ::= 10 ;;
                "$a" ::= V "cp" + 0 ;;
                ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               ("cp" ::= V "cp" + 1 ;;
                "cp$b" ::= V "cp$b" ;;
                "cp$e" ::= V "cp$e") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "st" + 0 ;;
               ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP)) ;;
           ("$a" ::= V "st" + 0 ;;
            ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
            "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           "$v" ::= BV.add 64 (V "cnt") 1 ;;
           "$a" ::= V "st" + 0 ;;
           ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          "pend" ::= BV.band 32 (V "frag") 63 ;;
          (CALL "sym_char" [V "pend"] ;;
           ("$v" ::= G "ret_sym_char" ;;
            "$a" ::= V "cp" + 0 ;;
            ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "cp" ::= V "cp" + 1 ;;
           "cp$b" ::= V "cp$b" ;;
           "cp$e" ::= V "cp$e") ;;
          "ph" ::= 0) (
          "go" ::= 0)))) ;;
  G "ret_write_symbols" ::= V "cp" - V "dst" ;;
  RET

def write_endBody : Cmd :=
  ("cp" ::= V "dst" + 0 ;;
   "cp$b" ::= V "dst$b" ;;
   "cp$e" ::= V "dst$e") ;;
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "width" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
   "ph" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (V "ph" ==? 1) (
    (WHEN (V "width" !=? 0) (
       ("$a" ::= V "st" + 0 ;;
        ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
        "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       WHEN (V "width" <=? V "cnt") (
         ("$v" ::= 10 ;;
          "$a" ::= V "cp" + 0 ;;
          ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("cp" ::= V "cp" + 1 ;;
          "cp$b" ::= V "cp$b" ;;
          "cp$e" ::= V "cp$e") ;;
         "$v" ::= 0 ;;
         "$a" ::= V "st" + 0 ;;
         ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP)) ;;
     ("$a" ::= V "st" + 0 ;;
      ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
      "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "$v" ::= BV.add 64 (V "cnt") 1 ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    (("$a" ::= V "st" + 24 ;;
      ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 1 <=? V "st$e") ;;
      "pend" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "pend" >=? 128) ("pend" ::= V "pend" - 256)) ;;
    (CALL "sym_char" [V "pend"] ;;
     ("$v" ::= G "ret_sym_char" ;;
      "$a" ::= V "cp" + 0 ;;
      ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "cp" ::= V "cp" + 1 ;;
     "cp$b" ::= V "cp$b" ;;
     "cp$e" ::= V "cp$e") ;;
    (WHEN (V "width" !=? 0) (
       ("$a" ::= V "st" + 0 ;;
        ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
        "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       WHEN (V "width" <=? V "cnt") (
         ("$v" ::= 10 ;;
          "$a" ::= V "cp" + 0 ;;
          ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("cp" ::= V "cp" + 1 ;;
          "cp$b" ::= V "cp$b" ;;
          "cp$e" ::= V "cp$e") ;;
         "$v" ::= 0 ;;
         "$a" ::= V "st" + 0 ;;
         ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP)) ;;
     ("$a" ::= V "st" + 0 ;;
      ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
      "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "$v" ::= BV.add 64 (V "cnt") 1 ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= 61 ;;
     "$a" ::= V "cp" + 0 ;;
     ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("cp" ::= V "cp" + 1 ;;
     "cp$b" ::= V "cp$b" ;;
     "cp$e" ::= V "cp$e") ;;
    (WHEN (V "width" !=? 0) (
       ("$a" ::= V "st" + 0 ;;
        ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
        "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       WHEN (V "width" <=? V "cnt") (
         ("$v" ::= 10 ;;
          "$a" ::= V "cp" + 0 ;;
          ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("cp" ::= V "cp" + 1 ;;
          "cp$b" ::= V "cp$b" ;;
          "cp$e" ::= V "cp$e") ;;
         "$v" ::= 0 ;;
         "$a" ::= V "st" + 0 ;;
         ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP)) ;;
     ("$a" ::= V "st" + 0 ;;
      ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
      "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "$v" ::= BV.add 64 (V "cnt") 1 ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= 61 ;;
     "$a" ::= V "cp" + 0 ;;
     ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "cp" ::= V "cp" + 1 ;;
    "cp$b" ::= V "cp$b" ;;
    "cp$e" ::= V "cp$e") (
    WHEN (V "ph" ==? 2) (
      (WHEN (V "width" !=? 0) (
         ("$a" ::= V "st" + 0 ;;
          ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
          "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         WHEN (V "width" <=? V "cnt") (
           ("$v" ::= 10 ;;
            "$a" ::= V "cp" + 0 ;;
            ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           ("cp" ::= V "cp" + 1 ;;
            "cp$b" ::= V "cp$b" ;;
            "cp$e" ::= V "cp$e") ;;
           "$v" ::= 0 ;;
           "$a" ::= V "st" + 0 ;;
           ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP)) ;;
       ("$a" ::= V "st" + 0 ;;
        ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
        "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       "$v" ::= BV.add 64 (V "cnt") 1 ;;
       "$a" ::= V "st" + 0 ;;
       ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      (("$a" ::= V "st" + 24 ;;
        ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 1 <=? V "st$e") ;;
        "pend" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "pend" >=? 128) ("pend" ::= V "pend" - 256)) ;;
      (CALL "sym_char" [V "pend"] ;;
       ("$v" ::= G "ret_sym_char" ;;
        "$a" ::= V "cp" + 0 ;;
        ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "cp" ::= V "cp" + 1 ;;
       "cp$b" ::= V "cp$b" ;;
       "cp$e" ::= V "cp$e") ;;
      (WHEN (V "width" !=? 0) (
         ("$a" ::= V "st" + 0 ;;
          ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
          "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         WHEN (V "width" <=? V "cnt") (
           ("$v" ::= 10 ;;
            "$a" ::= V "cp" + 0 ;;
            ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           ("cp" ::= V "cp" + 1 ;;
            "cp$b" ::= V "cp$b" ;;
            "cp$e" ::= V "cp$e") ;;
           "$v" ::= 0 ;;
           "$a" ::= V "st" + 0 ;;
           ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP)) ;;
       ("$a" ::= V "st" + 0 ;;
        ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
        "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       "$v" ::= BV.add 64 (V "cnt") 1 ;;
       "$a" ::= V "st" + 0 ;;
       ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$v" ::= 61 ;;
       "$a" ::= V "cp" + 0 ;;
       ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "cp" ::= V "cp" + 1 ;;
      "cp$b" ::= V "cp$b" ;;
      "cp$e" ::= V "cp$e")) ;;
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "width" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "width" !=? 0) (
    ("$v" ::= 10 ;;
     "$a" ::= V "cp" + 0 ;;
     ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "cp" ::= V "cp" + 1 ;;
    "cp$b" ::= V "cp$b" ;;
    "cp$e" ::= V "cp$e") ;;
  G "ret_write_end" ::= V "cp" - V "dst" ;;
  RET

/-- The writer of the library code over the input in chunks of `CHUNK` bytes,
72 symbols per line, one state across the calls: each chunk is copied into a
`CHUNK`-byte buffer and encoded into a `2 * CHUNK`-byte output buffer, then
the end call writes into the same output buffer; each output is appended to a
log of `2 * n + 8` bytes. The log, whose size grows with the input, is checked
for NULL. The C's `while (1) { ...; if (cnt == 0) break; ... }` runs while
`h_go` is 1. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_text_bound" : GVar), ("ret_sym_char" : GVar), ("ret_write_symbols" : GVar), ("ret_write_end" : GVar), ("g_alpha" : GVar), ("g_alpha$b" : GVar), ("g_alpha$e" : GVar), ("h_nomem" : GVar), ("h_pos" : GVar), ("h_total" : GVar), ("h_cnt" : GVar), ("h_go" : GVar), ("h_st" : GVar), ("h_st$b" : GVar), ("h_st$e" : GVar), ("h_in" : GVar), ("h_in$b" : GVar), ("h_in$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar)]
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
    (("writer_reset", proc ["st", "st$b", "st$e"] ["$a", "$v"] writer_resetBody) : PName × Proc),
    (("text_bound", proc ["k", "st", "st$b", "st$e"] ["cap", "need", "width", "nl", "$a", "$v"] text_boundBody) : PName × Proc),
    (("sym_char", proc ["v"] ["x", "$a", "$v"] sym_charBody) : PName × Proc),
    (("write_symbols", proc ["src", "src$b", "src$e", "src_len", "dst", "dst$b", "dst$e", "st", "st$b", "st$e"] [("sp" : Var), ("sp$b" : Var), ("sp$e" : Var), ("se" : Var), ("se$b" : Var), ("se$e" : Var), ("cp" : Var), ("cp$b" : Var), ("cp$e" : Var), ("width" : Var), ("pend" : Var), ("frag" : Var), ("cnt" : Var), ("ph" : Var), ("go" : Var), ("$a" : Var), ("$v" : Var)] write_symbolsBody) : PName × Proc),
    (("write_end", proc ["dst", "dst$b", "dst$e", "st", "st$b", "st$e"] ["cp", "cp$b", "cp$e", "width", "pend", "cnt", "ph", "$a", "$v"] write_endBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T953
