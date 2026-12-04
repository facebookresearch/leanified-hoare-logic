/-
  memsafe benchmark `memsafe_696`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T696Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause WITH PCRE2-exception
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T696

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
  ((G "$in" ::= 1 ;;
    G "$in$b" ::= 1 ;;
    G "$in$e" ::= 1 + G "$n" ;;
    G "heap_top" ::= (1 + G "$n" + 16) / 16 * 16 ;;
    G "stk_top" ::= G "mem_cap") ;;
   (CALL "galloc" [64] ;;
    (G "g_extra" ::= G "ret_galloc" + 0 ;;
     G "g_extra$b" ::= G "ret_galloc$b" ;;
     G "g_extra$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 0 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 0 &&? G "g_extra" + 0 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 1 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 1 &&? G "g_extra" + 1 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 2 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 2 &&? G "g_extra" + 2 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 3 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 3 &&? G "g_extra" + 3 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 4 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 4 &&? G "g_extra" + 4 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 5 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 5 &&? G "g_extra" + 5 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 6 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 6 &&? G "g_extra" + 6 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 7 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 7 &&? G "g_extra" + 7 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 8 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 8 &&? G "g_extra" + 8 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 9 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 9 &&? G "g_extra" + 9 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 10 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 10 &&? G "g_extra" + 10 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 11 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 11 &&? G "g_extra" + 11 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 12 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 12 &&? G "g_extra" + 12 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 13 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 13 &&? G "g_extra" + 13 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 14 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 14 &&? G "g_extra" + 14 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 15 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 15 &&? G "g_extra" + 15 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 16 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 16 &&? G "g_extra" + 16 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 17 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 17 &&? G "g_extra" + 17 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 18 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 18 &&? G "g_extra" + 18 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 19 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 19 &&? G "g_extra" + 19 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 20 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 20 &&? G "g_extra" + 20 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 21 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 21 &&? G "g_extra" + 21 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 22 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 22 &&? G "g_extra" + 22 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 23 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 23 &&? G "g_extra" + 23 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 24 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 24 &&? G "g_extra" + 24 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 25 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 25 &&? G "g_extra" + 25 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 26 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 26 &&? G "g_extra" + 26 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 27 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 27 &&? G "g_extra" + 27 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 28 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 28 &&? G "g_extra" + 28 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 29 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 29 &&? G "g_extra" + 29 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 30 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 30 &&? G "g_extra" + 30 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_extra" + 31 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 31 &&? G "g_extra" + 31 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 32 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 32 &&? G "g_extra" + 32 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 33 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 33 &&? G "g_extra" + 33 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 34 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 34 &&? G "g_extra" + 34 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 35 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 35 &&? G "g_extra" + 35 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 36 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 36 &&? G "g_extra" + 36 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 37 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 37 &&? G "g_extra" + 37 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 38 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 38 &&? G "g_extra" + 38 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 39 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 39 &&? G "g_extra" + 39 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 40 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 40 &&? G "g_extra" + 40 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 41 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 41 &&? G "g_extra" + 41 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 42 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 42 &&? G "g_extra" + 42 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 43 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 43 &&? G "g_extra" + 43 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 44 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 44 &&? G "g_extra" + 44 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 45 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 45 &&? G "g_extra" + 45 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 46 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 46 &&? G "g_extra" + 46 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_extra" + 47 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 47 &&? G "g_extra" + 47 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_extra" + 48 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 48 &&? G "g_extra" + 48 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_extra" + 49 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 49 &&? G "g_extra" + 49 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_extra" + 50 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 50 &&? G "g_extra" + 50 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_extra" + 51 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 51 &&? G "g_extra" + 51 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_extra" + 52 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 52 &&? G "g_extra" + 52 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_extra" + 53 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 53 &&? G "g_extra" + 53 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_extra" + 54 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 54 &&? G "g_extra" + 54 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_extra" + 55 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 55 &&? G "g_extra" + 55 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_extra" + 56 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 56 &&? G "g_extra" + 56 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_extra" + 57 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 57 &&? G "g_extra" + 57 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_extra" + 58 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 58 &&? G "g_extra" + 58 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_extra" + 59 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 59 &&? G "g_extra" + 59 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_extra" + 60 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 60 &&? G "g_extra" + 60 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_extra" + 61 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 61 &&? G "g_extra" + 61 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_extra" + 62 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 62 &&? G "g_extra" + 62 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_extra" + 63 ;;
     ASSERT (G "g_extra$b" <=? G "g_extra" + 63 &&? G "g_extra" + 63 + 1 <=? G "g_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [32] ;;
   (G "g_defaults" ::= G "ret_galloc" + 0 ;;
    G "g_defaults$b" ::= G "ret_galloc$b" ;;
    G "g_defaults$e" ::= G "ret_galloc$e") ;;
   (G "g_fn" ::= 1 ;;
    G "g_fn$b" ::= 0 ;;
    G "g_fn$e" ::= 0) ;;
   ("$v" ::= G "g_fn" ;;
    "$a" ::= G "g_defaults" + 0 ;;
    ASSERT (G "g_defaults$b" <=? G "g_defaults" + 0 &&? G "g_defaults" + 0 + 8 <=? G "g_defaults$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "g_fn$b" ;;
    "mend"⟦V "$a"⟧ ::= G "g_fn$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   (G "g_fn" ::= 2 ;;
    G "g_fn$b" ::= 0 ;;
    G "g_fn$e" ::= 0) ;;
   ("$v" ::= G "g_fn" ;;
    "$a" ::= G "g_defaults" + 8 ;;
    ASSERT (G "g_defaults$b" <=? G "g_defaults" + 8 &&? G "g_defaults" + 8 + 8 <=? G "g_defaults$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "g_fn$b" ;;
    "mend"⟦V "$a"⟧ ::= G "g_fn$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   (G "g_fn" ::= 0 ;;
    G "g_fn$b" ::= 0 ;;
    G "g_fn$e" ::= 0) ;;
   ("$v" ::= G "g_fn" ;;
    "$a" ::= G "g_defaults" + 16 ;;
    ASSERT (G "g_defaults$b" <=? G "g_defaults" + 16 &&? G "g_defaults" + 16 + 8 <=? G "g_defaults$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "g_fn$b" ;;
    "mend"⟦V "$a"⟧ ::= G "g_fn$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$v" ::= 47 ;;
    "$a" ::= G "g_defaults" + 24 ;;
    ASSERT (G "g_defaults$b" <=? G "g_defaults" + 24 &&? G "g_defaults" + 24 + 4 <=? G "g_defaults$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_defaults" + 28 ;;
    ASSERT (G "g_defaults$b" <=? G "g_defaults" + 28 &&? G "g_defaults" + 28 + 4 <=? G "g_defaults$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   (CALL "galloc" [15] ;;
    (G "g_specials" ::= G "ret_galloc" + 0 ;;
     G "g_specials$b" ::= G "ret_galloc$b" ;;
     G "g_specials$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 92 ;;
     "$a" ::= G "g_specials" + 0 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 0 &&? G "g_specials" + 0 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 63 ;;
     "$a" ::= G "g_specials" + 1 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 1 &&? G "g_specials" + 1 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_specials" + 2 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 2 &&? G "g_specials" + 2 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 43 ;;
     "$a" ::= G "g_specials" + 3 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 3 &&? G "g_specials" + 3 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 124 ;;
     "$a" ::= G "g_specials" + 4 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 4 &&? G "g_specials" + 4 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 46 ;;
     "$a" ::= G "g_specials" + 5 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 5 &&? G "g_specials" + 5 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 94 ;;
     "$a" ::= G "g_specials" + 6 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 6 &&? G "g_specials" + 6 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 36 ;;
     "$a" ::= G "g_specials" + 7 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 7 &&? G "g_specials" + 7 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 123 ;;
     "$a" ::= G "g_specials" + 8 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 8 &&? G "g_specials" + 8 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 125 ;;
     "$a" ::= G "g_specials" + 9 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 9 &&? G "g_specials" + 9 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 91 ;;
     "$a" ::= G "g_specials" + 10 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 10 &&? G "g_specials" + 10 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 93 ;;
     "$a" ::= G "g_specials" + 11 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 11 &&? G "g_specials" + 11 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 40 ;;
     "$a" ::= G "g_specials" + 12 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 12 &&? G "g_specials" + 12 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 41 ;;
     "$a" ::= G "g_specials" + 13 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 13 &&? G "g_specials" + 13 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_specials" + 14 ;;
     ASSERT (G "g_specials$b" <=? G "g_specials" + 14 &&? G "g_specials" + 14 + 1 <=? G "g_specials$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [14] ;;
   (G "g_esc_meta" ::= G "ret_galloc" + 0 ;;
    G "g_esc_meta$b" ::= G "ret_galloc$b" ;;
    G "g_esc_meta$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 40 ;;
    "$a" ::= G "g_esc_meta" + 0 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 0 &&? G "g_esc_meta" + 0 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 41 ;;
    "$a" ::= G "g_esc_meta" + 1 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 1 &&? G "g_esc_meta" + 1 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 123 ;;
    "$a" ::= G "g_esc_meta" + 2 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 2 &&? G "g_esc_meta" + 2 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 125 ;;
    "$a" ::= G "g_esc_meta" + 3 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 3 &&? G "g_esc_meta" + 3 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_esc_meta" + 4 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 4 &&? G "g_esc_meta" + 4 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 50 ;;
    "$a" ::= G "g_esc_meta" + 5 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 5 &&? G "g_esc_meta" + 5 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 51 ;;
    "$a" ::= G "g_esc_meta" + 6 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 6 &&? G "g_esc_meta" + 6 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 52 ;;
    "$a" ::= G "g_esc_meta" + 7 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 7 &&? G "g_esc_meta" + 7 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 53 ;;
    "$a" ::= G "g_esc_meta" + 8 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 8 &&? G "g_esc_meta" + 8 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 54 ;;
    "$a" ::= G "g_esc_meta" + 9 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 9 &&? G "g_esc_meta" + 9 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 55 ;;
    "$a" ::= G "g_esc_meta" + 10 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 10 &&? G "g_esc_meta" + 10 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 56 ;;
    "$a" ::= G "g_esc_meta" + 11 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 11 &&? G "g_esc_meta" + 11 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 57 ;;
    "$a" ::= G "g_esc_meta" + 12 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 12 &&? G "g_esc_meta" + 12 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_esc_meta" + 13 ;;
    ASSERT (G "g_esc_meta$b" <=? G "g_esc_meta" + 13 &&? G "g_esc_meta" + 13 + 1 <=? G "g_esc_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  WHEN (G "$n" <? 2) (
    G "h_short" ::= 1 ;;
    RET) ;;
  (("$a" ::= G "$in" + 0 ;;
    ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
    G "h_opts" ::= A "mem" (V "$a") + 256 * 0) ;;
   G "h_opts" ::= BV.band 32 (G "h_opts") (BV.compl 32 (BV.bor 32 2 16)) ;;
   CALL "malloc" [8] ;;
   (G "h_outp" ::= G "ret_malloc" + 0 ;;
    G "h_outp$b" ::= G "ret_malloc$b" ;;
    G "h_outp$e" ::= G "ret_malloc$e") ;;
   CALL "malloc" [8] ;;
   G "h_lenp" ::= G "ret_malloc" + 0 ;;
   G "h_lenp$b" ::= G "ret_malloc$b" ;;
   G "h_lenp$e" ::= G "ret_malloc$e") ;;
  ("$a" ::= G "$in" + 1 ;;
   ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
   "size" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "size" !=? 0) (CALL "malloc" [V "size"]) (CALL "malloc" [1]) ;;
  (G "h_buf" ::= G "ret_malloc" + 0 ;;
   G "h_buf$b" ::= G "ret_malloc$b" ;;
   G "h_buf$e" ::= G "ret_malloc$e") ;;
  ("$v" ::= G "h_buf" ;;
   "$a" ::= G "h_outp" + 0 ;;
   ASSERT (G "h_outp$b" <=? G "h_outp" + 0 &&? G "h_outp" + 0 + 8 <=? G "h_outp$e") ;;
   "mbase"⟦V "$a"⟧ ::= G "h_buf$b" ;;
   "mend"⟦V "$a"⟧ ::= G "h_buf$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "size" ;;
   "$a" ::= G "h_lenp" + 0 ;;
   ASSERT (G "h_lenp$b" <=? G "h_lenp" + 0 &&? G "h_lenp" + 0 + 8 <=? G "h_lenp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  CALL "rewrite_entry" [G "$in" + 2, G "$in$b", G "$in$e", BV.sub 64 (G "$n") 2, G "h_opts", G "h_outp" + 0, G "h_outp$b", G "h_outp$e", G "h_lenp" + 0, G "h_lenp$b", G "h_lenp$e", 0, 0, 0] ;;
  G "h_rc" ::= G "ret_rewrite_entry" ;;
  "$a" ::= G "h_outp" + 0 ;;
  ASSERT (G "h_outp$b" <=? G "h_outp" + 0 &&? G "h_outp" + 0 + 8 <=? G "h_outp$e") ;;
  G "h_out" ::= A "mem" (V "$a") ;;
  G "h_out$b" ::= A "mbase" (V "$a") ;;
  G "h_out$e" ::= A "mend" (V "$a")

def check_textBody : Cmd :=
  ("q" ::= V "str" + 0 ;;
   "q$b" ::= V "str$b" ;;
   "q$e" ::= V "str$e") ;;
  WHILE (V "len" !=? 0) (
    ("$a" ::= V "q" + 0 ;;
     ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "len" ::= BV.sub 64 (V "len") 1 ;;
    WHEN (V "c" >=? 128) (
      WHEN (V "c" <? 192) (
        ("$v" ::= BV.sub 64 (V "q" - V "str") 0 ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        G "ret_check_text" ::= -22 ;;
        RET) ;;
      WHEN (V "c" >=? 254) (
        ("$v" ::= BV.sub 64 (V "q" - V "str") 0 ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        G "ret_check_text" ::= -23 ;;
        RET) ;;
      ("$a" ::= G "g_extra" + BV.band 32 (V "c") 63 ;;
       ASSERT (G "g_extra$b" <=? G "g_extra" + BV.band 32 (V "c") 63 &&? G "g_extra" + BV.band 32 (V "c") 63 + 1 <=? G "g_extra$e") ;;
       "ab" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "len" <? V "ab") (
        ("$v" ::= V "q" - V "str" ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        "t" ::= BV.sub 64 (V "ab") (V "len") ;;
        WHEN (V "t" ==? 1) (
          G "ret_check_text" ::= (Expr.lit (-3)) ;;
          RET) ;;
        WHEN (V "t" ==? 2) (
          G "ret_check_text" ::= (Expr.lit (-4)) ;;
          RET) ;;
        WHEN (V "t" ==? 3) (
          G "ret_check_text" ::= (Expr.lit (-5)) ;;
          RET) ;;
        WHEN (V "t" ==? 4) (
          G "ret_check_text" ::= (Expr.lit (-6)) ;;
          RET) ;;
        WHEN (V "t" ==? 5) (
          G "ret_check_text" ::= (Expr.lit (-7)) ;;
          RET)) ;;
      "len" ::= BV.sub 64 (V "len") (V "ab") ;;
      ("q" ::= V "q" + 1 ;;
       "q$b" ::= V "q$b" ;;
       "q$e" ::= V "q$e") ;;
      ("$a" ::= V "q" + 0 ;;
       ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
       "d" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (BV.band 32 (V "d") 192 !=? 128) (
        ("$v" ::= BV.sub 64 (V "q" - V "str") 1 ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        G "ret_check_text" ::= (Expr.lit (-8)) ;;
        RET) ;;
      IF (V "ab" ==? 1) (
        WHEN (BV.band 32 (V "c") 62 ==? 0) (
          ("$v" ::= BV.sub 64 (V "q" - V "str") 1 ;;
           "$a" ::= V "err_at" + 0 ;;
           ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          G "ret_check_text" ::= (Expr.lit (-17)) ;;
          RET)) (
        IF (V "ab" ==? 2) (
          (("q" ::= V "q" + 1 ;;
            "q$b" ::= V "q$b" ;;
            "q$e" ::= V "q$e") ;;
           ("$a" ::= V "q" + 0 ;;
            ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (BV.band 32 (V "t") 192 !=? 128) (
             ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
              "$a" ::= V "err_at" + 0 ;;
              ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
             G "ret_check_text" ::= (Expr.lit (-9)) ;;
             RET)) ;;
          WHEN (V "c" ==? 224 &&? BV.band 32 (V "d") 32 ==? 0) (
            ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
             "$a" ::= V "err_at" + 0 ;;
             ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            G "ret_check_text" ::= (Expr.lit (-18)) ;;
            RET) ;;
          WHEN (V "c" ==? 237 &&? V "d" >=? 160) (
            ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
             "$a" ::= V "err_at" + 0 ;;
             ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            G "ret_check_text" ::= -16 ;;
            RET)) (
          IF (V "ab" ==? 3) (
            (("q" ::= V "q" + 1 ;;
              "q$b" ::= V "q$b" ;;
              "q$e" ::= V "q$e") ;;
             ("$a" ::= V "q" + 0 ;;
              ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (BV.band 32 (V "t") 192 !=? 128) (
               ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
                "$a" ::= V "err_at" + 0 ;;
                ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               G "ret_check_text" ::= (Expr.lit (-9)) ;;
               RET)) ;;
            (("q" ::= V "q" + 1 ;;
              "q$b" ::= V "q$b" ;;
              "q$e" ::= V "q$e") ;;
             ("$a" ::= V "q" + 0 ;;
              ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (BV.band 32 (V "t") 192 !=? 128) (
               ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
                "$a" ::= V "err_at" + 0 ;;
                ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               G "ret_check_text" ::= (Expr.lit (-10)) ;;
               RET)) ;;
            WHEN (V "c" ==? 240 &&? BV.band 32 (V "d") 48 ==? 0) (
              ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
               "$a" ::= V "err_at" + 0 ;;
               ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              G "ret_check_text" ::= (Expr.lit (-19)) ;;
              RET) ;;
            WHEN (V "c" >? 244 ||? V "c" ==? 244 &&? V "d" >? 143) (
              ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
               "$a" ::= V "err_at" + 0 ;;
               ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              G "ret_check_text" ::= -15 ;;
              RET)) (
            IF (V "ab" ==? 4) (
              (("q" ::= V "q" + 1 ;;
                "q$b" ::= V "q$b" ;;
                "q$e" ::= V "q$e") ;;
               ("$a" ::= V "q" + 0 ;;
                ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                "t" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (BV.band 32 (V "t") 192 !=? 128) (
                 ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
                  "$a" ::= V "err_at" + 0 ;;
                  ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) ;;
                 G "ret_check_text" ::= (Expr.lit (-9)) ;;
                 RET)) ;;
              (("q" ::= V "q" + 1 ;;
                "q$b" ::= V "q$b" ;;
                "q$e" ::= V "q$e") ;;
               ("$a" ::= V "q" + 0 ;;
                ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                "t" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (BV.band 32 (V "t") 192 !=? 128) (
                 ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
                  "$a" ::= V "err_at" + 0 ;;
                  ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) ;;
                 G "ret_check_text" ::= (Expr.lit (-10)) ;;
                 RET)) ;;
              (("q" ::= V "q" + 1 ;;
                "q$b" ::= V "q$b" ;;
                "q$e" ::= V "q$e") ;;
               ("$a" ::= V "q" + 0 ;;
                ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                "t" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (BV.band 32 (V "t") 192 !=? 128) (
                 ("$v" ::= BV.sub 64 (V "q" - V "str") 4 ;;
                  "$a" ::= V "err_at" + 0 ;;
                  ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) ;;
                 G "ret_check_text" ::= (Expr.lit (-11)) ;;
                 RET)) ;;
              WHEN (V "c" ==? 248 &&? BV.band 32 (V "d") 56 ==? 0) (
                ("$v" ::= BV.sub 64 (V "q" - V "str") 4 ;;
                 "$a" ::= V "err_at" + 0 ;;
                 ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                 "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                 "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                 "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                 "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                 "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                 SKIP) ;;
                G "ret_check_text" ::= (Expr.lit (-20)) ;;
                RET)) (
              WHEN (V "ab" ==? 5) (
                (("q" ::= V "q" + 1 ;;
                  "q$b" ::= V "q$b" ;;
                  "q$e" ::= V "q$e") ;;
                 ("$a" ::= V "q" + 0 ;;
                  ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (BV.band 32 (V "t") 192 !=? 128) (
                   ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
                    "$a" ::= V "err_at" + 0 ;;
                    ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) ;;
                   G "ret_check_text" ::= (Expr.lit (-9)) ;;
                   RET)) ;;
                (("q" ::= V "q" + 1 ;;
                  "q$b" ::= V "q$b" ;;
                  "q$e" ::= V "q$e") ;;
                 ("$a" ::= V "q" + 0 ;;
                  ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (BV.band 32 (V "t") 192 !=? 128) (
                   ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
                    "$a" ::= V "err_at" + 0 ;;
                    ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) ;;
                   G "ret_check_text" ::= (Expr.lit (-10)) ;;
                   RET)) ;;
                (("q" ::= V "q" + 1 ;;
                  "q$b" ::= V "q$b" ;;
                  "q$e" ::= V "q$e") ;;
                 ("$a" ::= V "q" + 0 ;;
                  ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (BV.band 32 (V "t") 192 !=? 128) (
                   ("$v" ::= BV.sub 64 (V "q" - V "str") 4 ;;
                    "$a" ::= V "err_at" + 0 ;;
                    ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) ;;
                   G "ret_check_text" ::= (Expr.lit (-11)) ;;
                   RET)) ;;
                (("q" ::= V "q" + 1 ;;
                  "q$b" ::= V "q$b" ;;
                  "q$e" ::= V "q$e") ;;
                 ("$a" ::= V "q" + 0 ;;
                  ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (BV.band 32 (V "t") 192 !=? 128) (
                   ("$v" ::= BV.sub 64 (V "q" - V "str") 5 ;;
                    "$a" ::= V "err_at" + 0 ;;
                    ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) ;;
                   G "ret_check_text" ::= (Expr.lit (-12)) ;;
                   RET)) ;;
                WHEN (V "c" ==? 252 &&? BV.band 32 (V "d") 60 ==? 0) (
                  ("$v" ::= BV.sub 64 (V "q" - V "str") 5 ;;
                   "$a" ::= V "err_at" + 0 ;;
                   ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                   SKIP) ;;
                  G "ret_check_text" ::= (Expr.lit (-21)) ;;
                  RET)))))) ;;
      WHEN (V "ab" >? 3) (
        ("$v" ::= BV.sub 64 (V "q" - V "str") (V "ab") ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        IF (V "ab" ==? 4) (
          G "ret_check_text" ::= -13 ;;
          RET) (
          G "ret_check_text" ::= -14 ;;
          RET))) ;;
    "q" ::= V "q" + 1 ;;
    "q$b" ::= V "q$b" ;;
    "q$e" ::= V "q$e") ;;
  G "ret_check_text" ::= 0 ;;
  RET

def find_charBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  (G "ret_find_char" ::= 0 ;;
   G "ret_find_char$b" ::= 0 ;;
   G "ret_find_char$e" ::= 0) ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? BV.cast 8 (V "c")) (
      (G "ret_find_char" ::= V "s" + V "i" ;;
       G "ret_find_char$b" ::= V "s$b" ;;
       G "ret_find_char$e" ::= V "s$e") ;;
      "go" ::= 0) (
      IF (V "x" ==? 0) ("go" ::= 0) ("i" ::= V "i" + 1)))

def plain_allocBody : Cmd :=
  CALL "malloc" [V "size"] ;;
  (G "ret_plain_alloc" ::= G "ret_malloc" + 0 ;;
   G "ret_plain_alloc$b" ::= G "ret_malloc$b" ;;
   G "ret_plain_alloc$e" ::= G "ret_malloc$e") ;;
  RET

def plain_releaseBody : Cmd :=
  CALL "free" [V "block" + 0, V "block$b", V "block$e"]

def ctl_allocBody : Cmd :=
  IF (V "ctl" ==? 0) (
    CALL "malloc" [V "size"] ;;
    "y" ::= G "ret_malloc" + 0 ;;
    "y$b" ::= G "ret_malloc$b" ;;
    "y$e" ::= G "ret_malloc$e") (
    ("$a" ::= V "ctl" + 0 ;;
     ASSERT (V "ctl$b" <=? V "ctl" + 0 &&? V "ctl" + 0 + 8 <=? V "ctl$e") ;;
     "fn" ::= A "mem" (V "$a") ;;
     "fn$b" ::= A "mbase" (V "$a") ;;
     "fn$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "ctl" + 16 ;;
     ASSERT (V "ctl$b" <=? V "ctl" + 16 &&? V "ctl" + 16 + 8 <=? V "ctl$e") ;;
     "data" ::= A "mem" (V "$a") ;;
     "data$b" ::= A "mbase" (V "$a") ;;
     "data$e" ::= A "mend" (V "$a")) ;;
    CALL "plain_alloc" [V "size", V "data" + 0, V "data$b", V "data$e"] ;;
    "y" ::= G "ret_plain_alloc" + 0 ;;
    "y$b" ::= G "ret_plain_alloc$b" ;;
    "y$e" ::= G "ret_plain_alloc$e") ;;
  WHEN (V "y" ==? 0) (
    (G "ret_ctl_alloc" ::= 0 ;;
     G "ret_ctl_alloc$b" ::= 0 ;;
     G "ret_ctl_alloc$e" ::= 0) ;;
    RET) ;;
  ("rec" ::= V "y" + 0 ;;
   "rec$b" ::= V "y$b" ;;
   "rec$e" ::= V "y$e") ;;
  IF (V "ctl" ==? 0) (
    ("fn" ::= 1 ;;
     "fn$b" ::= 0 ;;
     "fn$e" ::= 0) ;;
    ("$v" ::= V "fn" ;;
     "$a" ::= V "rec" + 0 ;;
     ASSERT (V "rec$b" <=? V "rec" + 0 &&? V "rec" + 0 + 8 <=? V "rec$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "fn$b" ;;
     "mend"⟦V "$a"⟧ ::= V "fn$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("fn" ::= 2 ;;
     "fn$b" ::= 0 ;;
     "fn$e" ::= 0) ;;
    ("$v" ::= V "fn" ;;
     "$a" ::= V "rec" + 8 ;;
     ASSERT (V "rec$b" <=? V "rec" + 8 &&? V "rec" + 8 + 8 <=? V "rec$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "fn$b" ;;
     "mend"⟦V "$a"⟧ ::= V "fn$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("data" ::= 0 ;;
     "data$b" ::= 0 ;;
     "data$e" ::= 0) ;;
    "$v" ::= V "data" ;;
    "$a" ::= V "rec" + 16 ;;
    ASSERT (V "rec$b" <=? V "rec" + 16 &&? V "rec" + 16 + 8 <=? V "rec$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "data$b" ;;
    "mend"⟦V "$a"⟧ ::= V "data$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) (
    CALL "memcpy" [V "rec" + 0, V "rec$b", V "rec$e", V "ctl" + 0, V "ctl$b", V "ctl$e", 24]) ;;
  (G "ret_ctl_alloc" ::= V "y" + 0 ;;
   G "ret_ctl_alloc$b" ::= V "y$b" ;;
   G "ret_ctl_alloc$e" ::= V "y$e") ;;
  RET

def release_rewrittenBody : Cmd :=
  WHEN (V "res" !=? 0) (
    ("rec" ::= V "res" + -24 ;;
     "rec$b" ::= V "res$b" ;;
     "rec$e" ::= V "res$e") ;;
    ("$a" ::= V "rec" + 8 ;;
     ASSERT (V "rec$b" <=? V "rec" + 8 &&? V "rec" + 8 + 8 <=? V "rec$e") ;;
     "fn" ::= A "mem" (V "$a") ;;
     "fn$b" ::= A "mbase" (V "$a") ;;
     "fn$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "rec" + 16 ;;
     ASSERT (V "rec$b" <=? V "rec" + 16 &&? V "rec" + 16 + 8 <=? V "rec$e") ;;
     "data" ::= A "mem" (V "$a") ;;
     "data$b" ::= A "mbase" (V "$a") ;;
     "data$e" ::= A "mend" (V "$a")) ;;
    CALL "plain_release" [V "rec" + 0, V "rec$b", V "rec$e", V "data" + 0, V "data$b", V "data$e"])

def rewrite_classicBody : Cmd :=
  ("q" ::= V "pat" + 0 ;;
   "q$b" ::= V "pat$b" ;;
   "q$e" ::= V "pat$e") ;;
  ("o" ::= V "dst" + 0 ;;
   "o$b" ::= V "dst$b" ;;
   "o$e" ::= V "dst$e") ;;
  ("o0" ::= V "o" + 0 ;;
   "o0$b" ::= V "o$b" ;;
   "o0$e" ::= V "o$e") ;;
  ("o_stop" ::= V "o" + (V "dst_len" - 1) ;;
   "o_stop$b" ::= V "o$b" ;;
   "o_stop$e" ::= V "o$e") ;;
  "total" ::= 0 ;;
  "depth" ::= 0 ;;
  "st" ::= 0 ;;
  "prior" ::= 0 ;;
  IF (BV.band 32 (V "kind") 8 !=? 0) ("ext" ::= 1) ("ext" ::= 0) ;;
  "lit_next" ::= 0 ;;
  ("$v" ::= V "src_len" ;;
   "$a" ::= V "lenp" + 0 ;;
   ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ((WHEN (V "o_stop" <=? V "o") (
      G "ret_rewrite_classic" ::= -48 ;;
      RET) ;;
    ("$v" ::= 40 ;;
     "$a" ::= V "o" + 0 ;;
     ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "o" ::= V "o" + 1 ;;
    "o$b" ::= V "o$b" ;;
    "o$e" ::= V "o$e") ;;
   (WHEN (V "o_stop" <=? V "o") (
      G "ret_rewrite_classic" ::= -48 ;;
      RET) ;;
    ("$v" ::= 42 ;;
     "$a" ::= V "o" + 0 ;;
     ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "o" ::= V "o" + 1 ;;
    "o$b" ::= V "o$b" ;;
    "o$e" ::= V "o$e") ;;
   (WHEN (V "o_stop" <=? V "o") (
      G "ret_rewrite_classic" ::= -48 ;;
      RET) ;;
    ("$v" ::= 78 ;;
     "$a" ::= V "o" + 0 ;;
     ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "o" ::= V "o" + 1 ;;
    "o$b" ::= V "o$b" ;;
    "o$e" ::= V "o$e") ;;
   (WHEN (V "o_stop" <=? V "o") (
      G "ret_rewrite_classic" ::= -48 ;;
      RET) ;;
    ("$v" ::= 85 ;;
     "$a" ::= V "o" + 0 ;;
     ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "o" ::= V "o" + 1 ;;
    "o$b" ::= V "o$b" ;;
    "o$e" ::= V "o$e") ;;
   (WHEN (V "o_stop" <=? V "o") (
      G "ret_rewrite_classic" ::= -48 ;;
      RET) ;;
    ("$v" ::= 76 ;;
     "$a" ::= V "o" + 0 ;;
     ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "o" ::= V "o" + 1 ;;
    "o$b" ::= V "o$b" ;;
    "o$e" ::= V "o$e") ;;
   (WHEN (V "o_stop" <=? V "o") (
      G "ret_rewrite_classic" ::= -48 ;;
      RET) ;;
    ("$v" ::= 41 ;;
     "$a" ::= V "o" + 0 ;;
     ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "o" ::= V "o" + 1 ;;
    "o$b" ::= V "o$b" ;;
    "o$e" ::= V "o$e") ;;
   SKIP) ;;
  WHILE (V "src_len" >? 0) (
    "total" ::= BV.add 64 (V "total") (V "o" - V "o0") ;;
    WHEN (V "dry" !=? 0) (
      "o" ::= V "dst" + 0 ;;
      "o$b" ::= V "dst$b" ;;
      "o$e" ::= V "dst$e") ;;
    ("o0" ::= V "o" + 0 ;;
     "o0$b" ::= V "o$b" ;;
     "o0$e" ::= V "o$e") ;;
    ("clen" ::= 1 ;;
     ("$a" ::= V "q" + 0 ;;
      ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "uni" !=? 0 &&? V "c" >=? 192) (
       IF (BV.band 32 (V "c") 32 ==? 0) (
         ("$a" ::= V "q" + 1 ;;
          ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
          "t1" ::= A "mem" (V "$a") + 256 * 0) ;;
         "c" ::= BV.bor 32 (BV.shl 32 (BV.band 32 (V "c") 31) 6) (BV.band 32 (V "t1") 63) ;;
         "clen" ::= V "clen" + 1) (
         IF (BV.band 32 (V "c") 16 ==? 0) (
           ("$a" ::= V "q" + 1 ;;
            ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
            "t1" ::= A "mem" (V "$a") + 256 * 0) ;;
           ("$a" ::= V "q" + 2 ;;
            ASSERT (V "q$b" <=? V "q" + 2 &&? V "q" + 2 + 1 <=? V "q$e") ;;
            "t2" ::= A "mem" (V "$a") + 256 * 0) ;;
           "c" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "c") 15) 12) (BV.shl 32 (BV.band 32 (V "t1") 63) 6)) (BV.band 32 (V "t2") 63) ;;
           "clen" ::= V "clen" + 2) (
           IF (BV.band 32 (V "c") 8 ==? 0) (
             ("$a" ::= V "q" + 1 ;;
              ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
              "t1" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("$a" ::= V "q" + 2 ;;
              ASSERT (V "q$b" <=? V "q" + 2 &&? V "q" + 2 + 1 <=? V "q$e") ;;
              "t2" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("$a" ::= V "q" + 3 ;;
              ASSERT (V "q$b" <=? V "q" + 3 &&? V "q" + 3 + 1 <=? V "q$e") ;;
              "t3" ::= A "mem" (V "$a") + 256 * 0) ;;
             "c" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "c") 7) 18) (BV.shl 32 (BV.band 32 (V "t1") 63) 12)) (BV.bor 32 (BV.shl 32 (BV.band 32 (V "t2") 63) 6) (BV.band 32 (V "t3") 63)) ;;
             "clen" ::= V "clen" + 3) (
             IF (BV.band 32 (V "c") 4 ==? 0) (
               ("$a" ::= V "q" + 1 ;;
                ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
                "t1" ::= A "mem" (V "$a") + 256 * 0) ;;
               ("$a" ::= V "q" + 2 ;;
                ASSERT (V "q$b" <=? V "q" + 2 &&? V "q" + 2 + 1 <=? V "q$e") ;;
                "t2" ::= A "mem" (V "$a") + 256 * 0) ;;
               ("$a" ::= V "q" + 3 ;;
                ASSERT (V "q$b" <=? V "q" + 3 &&? V "q" + 3 + 1 <=? V "q$e") ;;
                "t3" ::= A "mem" (V "$a") + 256 * 0) ;;
               ("$a" ::= V "q" + 4 ;;
                ASSERT (V "q$b" <=? V "q" + 4 &&? V "q" + 4 + 1 <=? V "q$e") ;;
                "t4" ::= A "mem" (V "$a") + 256 * 0) ;;
               "c" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "c") 3) 24) (BV.bor 32 (BV.shl 32 (BV.band 32 (V "t1") 63) 18) (BV.shl 32 (BV.band 32 (V "t2") 63) 12))) (BV.bor 32 (BV.shl 32 (BV.band 32 (V "t3") 63) 6) (BV.band 32 (V "t4") 63)) ;;
               "clen" ::= V "clen" + 4) (
               ("$a" ::= V "q" + 1 ;;
                ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
                "t1" ::= A "mem" (V "$a") + 256 * 0) ;;
               ("$a" ::= V "q" + 2 ;;
                ASSERT (V "q$b" <=? V "q" + 2 &&? V "q" + 2 + 1 <=? V "q$e") ;;
                "t2" ::= A "mem" (V "$a") + 256 * 0) ;;
               ("$a" ::= V "q" + 3 ;;
                ASSERT (V "q$b" <=? V "q" + 3 &&? V "q" + 3 + 1 <=? V "q$e") ;;
                "t3" ::= A "mem" (V "$a") + 256 * 0) ;;
               ("$a" ::= V "q" + 4 ;;
                ASSERT (V "q$b" <=? V "q" + 4 &&? V "q" + 4 + 1 <=? V "q$e") ;;
                "t4" ::= A "mem" (V "$a") + 256 * 0) ;;
               ("$a" ::= V "q" + 5 ;;
                ASSERT (V "q$b" <=? V "q" + 5 &&? V "q" + 5 + 1 <=? V "q$e") ;;
                "t5" ::= A "mem" (V "$a") + 256 * 0) ;;
               "c" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "c") 1) 30) (BV.bor 32 (BV.shl 32 (BV.band 32 (V "t1") 63) 24) (BV.shl 32 (BV.band 32 (V "t2") 63) 18))) (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "t3") 63) 12) (BV.shl 32 (BV.band 32 (V "t4") 63) 6)) (BV.band 32 (V "t5") 63)) ;;
               "clen" ::= V "clen" + 5)))))) ;;
    ("q" ::= V "q" + V "clen" ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    "src_len" ::= BV.sub 64 (V "src_len") (V "clen") ;;
    IF (V "lit_next" !=? 0) ("sc" ::= 0) ("sc" ::= V "c") ;;
    "lit_next" ::= 0 ;;
    IF (V "st" >=? 3) (
      IF (V "c" ==? 93) (
        ((WHEN (V "o_stop" <=? V "o") (
            G "ret_rewrite_classic" ::= -48 ;;
            RET) ;;
          ("$v" ::= 93 ;;
           "$a" ::= V "o" + 0 ;;
           ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "o" ::= V "o" + 1 ;;
          "o$b" ::= V "o$b" ;;
          "o$e" ::= V "o$e") ;;
         SKIP) ;;
        "st" ::= 2) (
        "sw" ::= V "st" ;;
        "fall" ::= 0 ;;
        "go" ::= 1 ;;
        WHEN (V "sw" ==? 5) (
          WHEN (!? (V "c" >=? 97 &&? V "c" <=? 122)) (
            "st" ::= 3 ;;
            "t" ::= 0 ;;
            WHEN (V "c" ==? 58 &&? V "src_len" >? 0) (
              "$a" ::= V "q" + 0 ;;
              ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
            IF (V "c" ==? 58 &&? V "src_len" >? 0 &&? V "t" ==? 93) (
              ((WHEN (V "o_stop" <=? V "o") (
                  G "ret_rewrite_classic" ::= -48 ;;
                  RET) ;;
                ("$v" ::= 58 ;;
                 "$a" ::= V "o" + 0 ;;
                 ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) ;;
                "o" ::= V "o" + 1 ;;
                "o$b" ::= V "o$b" ;;
                "o$e" ::= V "o$e") ;;
               (WHEN (V "o_stop" <=? V "o") (
                  G "ret_rewrite_classic" ::= -48 ;;
                  RET) ;;
                ("$v" ::= 93 ;;
                 "$a" ::= V "o" + 0 ;;
                 ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) ;;
                "o" ::= V "o" + 1 ;;
                "o$b" ::= V "o$b" ;;
                "o$e" ::= V "o$e") ;;
               SKIP) ;;
              "src_len" ::= BV.sub 64 (V "src_len") 1 ;;
              ("q" ::= V "q" + 1 ;;
               "q$b" ::= V "q$b" ;;
               "q$e" ::= V "q$e") ;;
              "go" ::= 0) (
              "fall" ::= 1))) ;;
        WHEN (V "sw" ==? 3 ||? V "fall" ==? 1) (WHEN (V "c" ==? 91) ("st" ::= 4)) ;;
        WHEN (V "sw" ==? 4) (WHEN (V "c" ==? 58) ("st" ::= 5)) ;;
        WHEN (V "go" ==? 1) (
          WHEN (V "c" ==? 92) (
            (WHEN (V "o_stop" <=? V "o") (
               G "ret_rewrite_classic" ::= -48 ;;
               RET) ;;
             ("$v" ::= 92 ;;
              "$a" ::= V "o" + 0 ;;
              ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             "o" ::= V "o" + 1 ;;
             "o$b" ::= V "o$b" ;;
             "o$e" ::= V "o$e") ;;
            SKIP) ;;
          WHEN (V "o_stop" <? V "o" + V "clen") (
            G "ret_rewrite_classic" ::= -48 ;;
            RET) ;;
          CALL "memcpy" [V "o" + 0, V "o$b", V "o$e", V "q" + -V "clen", V "q$b", V "q$e", V "clen"] ;;
          "o" ::= V "o" + V "clen" ;;
          "o$b" ::= V "o$b" ;;
          "o$e" ::= V "o$e"))) (
      "esc" ::= 0 ;;
      "spec" ::= 0 ;;
      "dflt" ::= 0 ;;
      IF (V "sc" ==? 91) (
        ((WHEN (V "o_stop" <=? V "o") (
            G "ret_rewrite_classic" ::= -48 ;;
            RET) ;;
          ("$v" ::= 91 ;;
           "$a" ::= V "o" + 0 ;;
           ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "o" ::= V "o" + 1 ;;
          "o$b" ::= V "o$b" ;;
          "o$e" ::= V "o$e") ;;
         SKIP) ;;
        "st" ::= 3 ;;
        WHEN (V "src_len" >? 0) (
          ("$a" ::= V "q" + 0 ;;
           ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
           "t" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "t" ==? 94) (
            (("q" ::= V "q" + 1 ;;
              "q$b" ::= V "q$b" ;;
              "q$e" ::= V "q$e") ;;
             "src_len" ::= BV.sub 64 (V "src_len") 1) ;;
            (WHEN (V "o_stop" <=? V "o") (
               G "ret_rewrite_classic" ::= -48 ;;
               RET) ;;
             ("$v" ::= 94 ;;
              "$a" ::= V "o" + 0 ;;
              ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             "o" ::= V "o" + 1 ;;
             "o$b" ::= V "o$b" ;;
             "o$e" ::= V "o$e") ;;
            SKIP) ;;
          WHEN (V "src_len" >? 0) (
            ("$a" ::= V "q" + 0 ;;
             ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
             "t" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "t" ==? 93) (
              (("q" ::= V "q" + 1 ;;
                "q$b" ::= V "q$b" ;;
                "q$e" ::= V "q$e") ;;
               "src_len" ::= BV.sub 64 (V "src_len") 1) ;;
              (WHEN (V "o_stop" <=? V "o") (
                 G "ret_rewrite_classic" ::= -48 ;;
                 RET) ;;
               ("$v" ::= 93 ;;
                "$a" ::= V "o" + 0 ;;
                ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "o" ::= V "o" + 1 ;;
               "o$b" ::= V "o$b" ;;
               "o$e" ::= V "o$e") ;;
              SKIP)))) (
        IF (V "sc" ==? 92) (
          WHEN (V "src_len" ==? 0) (
            G "ret_rewrite_classic" ::= 101 ;;
            RET) ;;
          IF (V "ext" !=? 0) (
            "lit_next" ::= 1) (
            "hit" ::= 0 ;;
            ("$a" ::= V "q" + 0 ;;
             ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
             "t" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "t" <? 255) (
              ("$a" ::= V "q" + 0 ;;
               ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
               "t" ::= A "mem" (V "$a") + 256 * 0) ;;
              CALL "find_char" [G "g_esc_meta" + 0, G "g_esc_meta$b", G "g_esc_meta$e", V "t"] ;;
              WHEN (G "ret_find_char" !=? 0) ("hit" ::= 1)) ;;
            IF (V "hit" ==? 1) (
              ("$a" ::= V "q" + 0 ;;
               ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
               "t" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "t" >=? 48) (
                ("$a" ::= V "q" + 0 ;;
                 ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                 "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "t" <=? 57) (
                  (WHEN (V "o_stop" <=? V "o") (
                     G "ret_rewrite_classic" ::= -48 ;;
                     RET) ;;
                   ("$v" ::= 92 ;;
                    "$a" ::= V "o" + 0 ;;
                    ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    SKIP) ;;
                   "o" ::= V "o" + 1 ;;
                   "o$b" ::= V "o$b" ;;
                   "o$e" ::= V "o$e") ;;
                  SKIP)) ;;
              WHEN (V "o_stop" <? V "o" + 1) (
                G "ret_rewrite_classic" ::= -48 ;;
                RET) ;;
              ("$a" ::= V "q" + 0 ;;
               ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
               "t" ::= A "mem" (V "$a") + 256 * 0) ;;
              ("$v" ::= V "t" ;;
               "$a" ::= V "o" + 0 ;;
               ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "prior" ::= V "t" ;;
              ("o" ::= V "o" + 1 ;;
               "o$b" ::= V "o$b" ;;
               "o$e" ::= V "o$e") ;;
              ("q" ::= V "q" + 1 ;;
               "q$b" ::= V "q$b" ;;
               "q$e" ::= V "q$e") ;;
              "src_len" ::= BV.sub 64 (V "src_len") 1) (
              "lit_next" ::= 1))) (
          IF (V "sc" ==? 41) (
            IF (V "ext" ==? 0 ||? V "depth" ==? 0) (
              "esc" ::= 1) (
              "depth" ::= BV.sub 32 (V "depth") 1 ;;
              "spec" ::= 1)) (
            IF (V "sc" ==? 40 ||? V "sc" ==? 63 ||? V "sc" ==? 43 ||? V "sc" ==? 123 ||? V "sc" ==? 125 ||? V "sc" ==? 124) (
              WHEN (V "sc" ==? 40) ("depth" ::= BV.add 32 (V "depth") 1) ;;
              IF (V "ext" ==? 0) (
                "esc" ::= 1) (
                "st" ::= 2 ;;
                "spec" ::= 1)) (
              IF (V "sc" ==? 46 ||? V "sc" ==? 36) (
                "st" ::= 2 ;;
                "spec" ::= 1) (
                IF (V "sc" ==? 42) (
                  WHEN (V "prior" !=? 42) (
                    IF (V "ext" ==? 0 &&? (V "st" <? 2 ||? V "prior" ==? 40)) (
                      "esc" ::= 1) (
                      "spec" ::= 1))) (
                  IF (V "sc" ==? 94) (
                    IF (V "ext" !=? 0) (
                      "spec" ::= 1) (
                      IF (V "st" ==? 0 ||? V "prior" ==? 40) (
                        "st" ::= 1 ;;
                        "spec" ::= 1) (
                        "dflt" ::= 1))) (
                    "dflt" ::= 1))))))) ;;
      WHEN (V "dflt" ==? 1) (
        WHEN (V "c" <? 255) (
          CALL "find_char" [G "g_specials" + 0, G "g_specials$b", G "g_specials$e", V "c"] ;;
          WHEN (G "ret_find_char" !=? 0) ("esc" ::= 1)) ;;
        WHEN (V "esc" ==? 0) (
          "prior" ::= 255 ;;
          (WHEN (V "o_stop" <? V "o" + V "clen") (
             G "ret_rewrite_classic" ::= -48 ;;
             RET) ;;
           CALL "memcpy" [V "o" + 0, V "o$b", V "o$e", V "q" + -V "clen", V "q$b", V "q$e", V "clen"] ;;
           "o" ::= V "o" + V "clen" ;;
           "o$b" ::= V "o$b" ;;
           "o$e" ::= V "o$e") ;;
          "st" ::= 2)) ;;
      WHEN (V "esc" ==? 1) (
        ((WHEN (V "o_stop" <=? V "o") (
            G "ret_rewrite_classic" ::= -48 ;;
            RET) ;;
          ("$v" ::= 92 ;;
           "$a" ::= V "o" + 0 ;;
           ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "o" ::= V "o" + 1 ;;
          "o$b" ::= V "o$b" ;;
          "o$e" ::= V "o$e") ;;
         SKIP) ;;
        "prior" ::= 255 ;;
        (WHEN (V "o_stop" <? V "o" + V "clen") (
           G "ret_rewrite_classic" ::= -48 ;;
           RET) ;;
         CALL "memcpy" [V "o" + 0, V "o$b", V "o$e", V "q" + -V "clen", V "q$b", V "q$e", V "clen"] ;;
         "o" ::= V "o" + V "clen" ;;
         "o$b" ::= V "o$b" ;;
         "o$e" ::= V "o$e") ;;
        "st" ::= 2) ;;
      WHEN (V "spec" ==? 1) (
        "prior" ::= V "c" ;;
        WHEN (V "o_stop" <? V "o" + 1) (
          G "ret_rewrite_classic" ::= -48 ;;
          RET) ;;
        ("$v" ::= V "c" ;;
         "$a" ::= V "o" + 0 ;;
         ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "o" ::= V "o" + 1 ;;
        "o$b" ::= V "o$b" ;;
        "o$e" ::= V "o$e"))) ;;
  WHEN (V "st" >=? 3) (
    G "ret_rewrite_classic" ::= 106 ;;
    RET) ;;
  "total" ::= BV.add 64 (V "total") (V "o" - V "o0") ;;
  ("$v" ::= V "total" ;;
   "$a" ::= V "lenp" + 0 ;;
   ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "o" + 0 ;;
   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("o" ::= V "o" + 1 ;;
   "o$b" ::= V "o$b" ;;
   "o$e" ::= V "o$e") ;;
  G "ret_rewrite_classic" ::= 0 ;;
  RET

def rewrite_entryBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("nul1" ::= G "ret_alloca" + 0 ;;
    "nul1$b" ::= G "ret_alloca$b" ;;
    "nul1$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 205 ;;
    "$a" ::= V "nul1" + 0 ;;
    ASSERT (V "nul1$b" <=? V "nul1" + 0 &&? V "nul1" + 0 + 1 <=? V "nul1$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "alloca" [100] ;;
   ("scratch_buf" ::= G "ret_alloca" + 0 ;;
    "scratch_buf$b" ::= G "ret_alloca$b" ;;
    "scratch_buf$e" ::= G "ret_alloca$e") ;;
   ("dst" ::= V "scratch_buf" + 0 ;;
    "dst$b" ::= V "scratch_buf$b" ;;
    "dst$e" ::= V "scratch_buf$e") ;;
   "dst_len" ::= 100 ;;
   IF (BV.band 32 (V "opts") 1 !=? 0) ("uni" ::= 1) ("uni" ::= 0) ;;
   "kind" ::= BV.band 32 (V "opts") 28 ;;
   WHEN (V "pat" ==? 0 &&? V "src_len" ==? 0) (
     "pat" ::= V "nul1" + 0 ;;
     "pat$b" ::= V "nul1$b" ;;
     "pat$e" ::= V "nul1$e") ;;
   WHEN (V "pat" ==? 0 ||? V "lenp" ==? 0) (
     WHEN (V "lenp" !=? 0) (
       "$v" ::= 0 ;;
       "$a" ::= V "lenp" + 0 ;;
       ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
     G "ret_rewrite_entry" ::= -51 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (BV.band 32 (V "opts") (BV.compl 32 127) !=? 0 ||? BV.band 32 (V "kind") (BV.add 32 (BV.compl 32 (V "kind")) 1) !=? V "kind" ||? V "kind" ==? 0) (
     ("$v" ::= 0 ;;
      "$a" ::= V "lenp" + 0 ;;
      ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     G "ret_rewrite_entry" ::= -34 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "src_len" ==? 18446744073709551615) (
     CALL "strlen" [V "pat" + 0, V "pat$b", V "pat$e"] ;;
     "src_len" ::= G "ret_strlen") ;;
   WHEN (V "ctx" ==? 0) (
     "ctx" ::= G "g_defaults" + 0 ;;
     "ctx$b" ::= G "g_defaults$b" ;;
     "ctx$e" ::= G "g_defaults$e") ;;
   WHEN (V "uni" !=? 0 &&? BV.band 32 (V "opts") 2 ==? 0) (
     CALL "alloca" [8] ;;
     ("bad_at" ::= G "ret_alloca" + 0 ;;
      "bad_at$b" ::= G "ret_alloca$b" ;;
      "bad_at$e" ::= G "ret_alloca$e") ;;
     CALL "check_text" [V "pat" + 0, V "pat$b", V "pat$e", V "src_len", V "bad_at" + 0, V "bad_at$b", V "bad_at$e"] ;;
     "rc" ::= G "ret_check_text" ;;
     WHEN (V "rc" !=? 0) (
       ("$a" ::= V "bad_at" + 0 ;;
        ASSERT (V "bad_at$b" <=? V "bad_at" + 0 &&? V "bad_at" + 0 + 8 <=? V "bad_at$e") ;;
        "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       ("$v" ::= V "v" ;;
        "$a" ::= V "lenp" + 0 ;;
        ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
       G "ret_rewrite_entry" ::= V "rc" ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   WHEN (V "outp" !=? 0) (
     ("$a" ::= V "outp" + 0 ;;
      ASSERT (V "outp$b" <=? V "outp" + 0 &&? V "outp" + 0 + 8 <=? V "outp$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "t" !=? 0) (
       ("$a" ::= V "outp" + 0 ;;
        ASSERT (V "outp$b" <=? V "outp" + 0 &&? V "outp" + 0 + 8 <=? V "outp$e") ;;
        "dst" ::= A "mem" (V "$a") ;;
        "dst$b" ::= A "mbase" (V "$a") ;;
        "dst$e" ::= A "mend" (V "$a")) ;;
       "$a" ::= V "lenp" + 0 ;;
       ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
       "dst_len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0))))))))) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 2) (
     "dry" ::= 1 ;;
     WHEN (V "outp" !=? 0) (
       ("$a" ::= V "outp" + 0 ;;
        ASSERT (V "outp$b" <=? V "outp" + 0 &&? V "outp" + 0 + 8 <=? V "outp$e") ;;
        "t" ::= A "mem" (V "$a") ;;
        "t$b" ::= A "mbase" (V "$a") ;;
        "t$e" ::= A "mend" (V "$a")) ;;
       WHEN (V "t" !=? 0) ("dry" ::= 0)) ;;
     IF (V "kind" ==? 16) (
       STOP) (
       IF (V "kind" ==? 4 ||? V "kind" ==? 8) (
         CALL "rewrite_classic" [(V "kind" : Expr), (V "pat" + 0 : Expr), (V "pat$b" : Expr), (V "pat$e" : Expr), (V "src_len" : Expr), (V "uni" : Expr), (V "dst" + 0 : Expr), (V "dst$b" : Expr), (V "dst$e" : Expr), (V "dst_len" : Expr), (V "lenp" + 0 : Expr), (V "lenp$b" : Expr), (V "lenp$e" : Expr), (V "dry" : Expr), (V "ctx" + 0 : Expr), (V "ctx$b" : Expr), (V "ctx$e" : Expr)] ;;
         "rc" ::= G "ret_rewrite_classic") (
         ("$v" ::= 0 ;;
          "$a" ::= V "lenp" + 0 ;;
          ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
          "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
          "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
          "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
          SKIP) ;;
         G "ret_rewrite_entry" ::= -44 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     WHEN (V "rc" !=? 0) (
       G "ret_rewrite_entry" ::= V "rc" ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     WHEN (V "outp" ==? 0) (
       G "ret_rewrite_entry" ::= V "rc" ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "outp" + 0 ;;
      ASSERT (V "outp$b" <=? V "outp" + 0 &&? V "outp" + 0 + 8 <=? V "outp$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "t" !=? 0) (
       G "ret_rewrite_entry" ::= V "rc" ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "lenp" + 0 ;;
      ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     IF (V "v" >? 18446744073709551590) (
       ("$v" ::= 0 ;;
        "$a" ::= V "lenp" + 0 ;;
        ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
       G "ret_rewrite_entry" ::= -48 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       ("$a" ::= V "lenp" + 0 ;;
        ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
        "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       CALL "ctl_alloc" [BV.add 64 24 (BV.add 64 (V "v") 1), V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
       ("blk" ::= G "ret_ctl_alloc" + 0 ;;
        "blk$b" ::= G "ret_ctl_alloc$b" ;;
        "blk$e" ::= G "ret_ctl_alloc$e") ;;
       WHEN (V "blk" ==? 0) (
         ("$v" ::= 0 ;;
          "$a" ::= V "lenp" + 0 ;;
          ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
          "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
          "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
          "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
          SKIP) ;;
         G "ret_rewrite_entry" ::= -48 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("t" ::= V "blk" + 24 ;;
      "t$b" ::= V "blk$b" ;;
      "t$e" ::= V "blk$e") ;;
     ("$v" ::= V "t" ;;
      "$a" ::= V "outp" + 0 ;;
      ASSERT (V "outp$b" <=? V "outp" + 0 &&? V "outp" + 0 + 8 <=? V "outp$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
      "mend"⟦V "$a"⟧ ::= V "t$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     ("$a" ::= V "outp" + 0 ;;
      ASSERT (V "outp$b" <=? V "outp" + 0 &&? V "outp" + 0 + 8 <=? V "outp$e") ;;
      "dst" ::= A "mem" (V "$a") ;;
      "dst$b" ::= A "mbase" (V "$a") ;;
      "dst$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "lenp" + 0 ;;
      ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "dst_len" ::= BV.add 64 (V "v") 1 ;;
     "i" ::= V "i" + 1) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "lenp" + 0 ;;
    ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_rewrite_entry" ::= -44 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- the library code's entry point writing into a caller's buffer: the options
from the first input byte, the buffer size from the second, the pattern the
rest of the input. The buffer is `malloc(size)` (`malloc(1)` for a size of
0), `*h_outp` points at it and `*h_lenp` holds the size; no context. An input
shorter than two bytes sets `h_short` and calls nothing. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_check_text" : GVar), ("g_extra" : GVar), ("g_extra$b" : GVar), ("g_extra$e" : GVar), ("ret_rewrite_entry" : GVar), ("ret_rewrite_classic" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("ret_plain_alloc" : GVar), ("ret_plain_alloc$b" : GVar), ("ret_plain_alloc$e" : GVar), ("ret_ctl_alloc" : GVar), ("ret_ctl_alloc$b" : GVar), ("ret_ctl_alloc$e" : GVar), ("g_defaults" : GVar), ("g_defaults$b" : GVar), ("g_defaults$e" : GVar), ("g_specials" : GVar), ("g_specials$b" : GVar), ("g_specials$e" : GVar), ("g_esc_meta" : GVar), ("g_esc_meta$b" : GVar), ("g_esc_meta$e" : GVar), ("g_fn" : GVar), ("g_fn$b" : GVar), ("g_fn$e" : GVar), ("h_opts" : GVar), ("h_short" : GVar), ("h_rc" : GVar), ("h_outp" : GVar), ("h_outp$b" : GVar), ("h_outp$e" : GVar), ("h_lenp" : GVar), ("h_lenp$b" : GVar), ("h_lenp$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_buf" : GVar), ("h_buf$b" : GVar), ("h_buf$e" : GVar)]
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
    (("main", proc [] ["size", "$a", "$v"] mainBody) : PName × Proc),
    (("check_text", proc ["str", "str$b", "str$e", "len", "err_at", "err_at$b", "err_at$e"] ["c", "ab", "d", "t", "q", "q$b", "q$e", "$a", "$v"] check_textBody) : PName × Proc),
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["i", "x", "go", "$a", "$v"] find_charBody) : PName × Proc),
    (("plain_alloc", proc ["size", "data", "data$b", "data$e"] ["$a", "$v"] plain_allocBody) : PName × Proc),
    (("plain_release", proc ["block", "block$b", "block$e", "data", "data$b", "data$e"] ["$a", "$v"] plain_releaseBody) : PName × Proc),
    (("ctl_alloc", proc ["size", "ctl", "ctl$b", "ctl$e"] ["y", "y$b", "y$e", "fn", "fn$b", "fn$e", "data", "data$b", "data$e", "rec", "rec$b", "rec$e", "$a", "$v"] ctl_allocBody) : PName × Proc),
    (("release_rewritten", proc ["res", "res$b", "res$e"] ["rec", "rec$b", "rec$e", "fn", "fn$b", "fn$e", "data", "data$b", "data$e", "$a", "$v"] release_rewrittenBody) : PName × Proc),
    (("rewrite_classic", proc [("kind" : Var), ("pat" : Var), ("pat$b" : Var), ("pat$e" : Var), ("src_len" : Var), ("uni" : Var), ("dst" : Var), ("dst$b" : Var), ("dst$e" : Var), ("dst_len" : Var), ("lenp" : Var), ("lenp$b" : Var), ("lenp$e" : Var), ("dry" : Var), ("ctx" : Var), ("ctx$b" : Var), ("ctx$e" : Var)] [("total" : Var), ("depth" : Var), ("st" : Var), ("prior" : Var), ("ext" : Var), ("lit_next" : Var), ("c" : Var), ("clen" : Var), ("sc" : Var), ("sw" : Var), ("fall" : Var), ("go" : Var), ("esc" : Var), ("spec" : Var), ("dflt" : Var), ("hit" : Var), ("t" : Var), ("t1" : Var), ("t2" : Var), ("t3" : Var), ("t4" : Var), ("t5" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("o0" : Var), ("o0$b" : Var), ("o0$e" : Var), ("o_stop" : Var), ("o_stop$b" : Var), ("o_stop$e" : Var), ("$a" : Var), ("$v" : Var)] rewrite_classicBody) : PName × Proc),
    (("rewrite_entry", proc ["pat", "pat$b", "pat$e", "src_len", "opts", "outp", "outp$b", "outp$e", "lenp", "lenp$b", "lenp$e", "ctx", "ctx$b", "ctx$e"] [("dst_len" : Var), ("uni" : Var), ("kind" : Var), ("i" : Var), ("dry" : Var), ("rc" : Var), ("v" : Var), ("nul1" : Var), ("nul1$b" : Var), ("nul1$e" : Var), ("scratch_buf" : Var), ("scratch_buf$b" : Var), ("scratch_buf$e" : Var), ("dst" : Var), ("dst$b" : Var), ("dst$e" : Var), ("bad_at" : Var), ("bad_at$b" : Var), ("bad_at$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("blk" : Var), ("blk$b" : Var), ("blk$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] rewrite_entryBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T696
