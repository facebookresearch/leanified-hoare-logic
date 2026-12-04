/-
  memsafe benchmark `memsafe_713`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T713Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND blessing
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T713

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
  "$sp" ::= G "stk_top" ;;
  ((G "$in" ::= 1 ;;
    G "$in$b" ::= 1 ;;
    G "$in$e" ::= 1 + G "$n" ;;
    G "heap_top" ::= (1 + G "$n" + 16) / 16 * 16 ;;
    G "stk_top" ::= G "mem_cap") ;;
   (CALL "galloc" [64] ;;
    (G "g_lead" ::= G "ret_galloc" + 0 ;;
     G "g_lead$b" ::= G "ret_galloc$b" ;;
     G "g_lead$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_lead" + 1 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 1 &&? G "g_lead" + 1 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_lead" + 2 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 2 &&? G "g_lead" + 2 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_lead" + 3 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 3 &&? G "g_lead" + 3 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_lead" + 4 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 4 &&? G "g_lead" + 4 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_lead" + 5 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 5 &&? G "g_lead" + 5 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_lead" + 6 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 6 &&? G "g_lead" + 6 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 7 ;;
     "$a" ::= G "g_lead" + 7 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 7 &&? G "g_lead" + 7 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_lead" + 8 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 8 &&? G "g_lead" + 8 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 9 ;;
     "$a" ::= G "g_lead" + 9 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 9 &&? G "g_lead" + 9 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_lead" + 10 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 10 &&? G "g_lead" + 10 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 11 ;;
     "$a" ::= G "g_lead" + 11 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 11 &&? G "g_lead" + 11 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_lead" + 12 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 12 &&? G "g_lead" + 12 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 13 ;;
     "$a" ::= G "g_lead" + 13 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 13 &&? G "g_lead" + 13 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 14 ;;
     "$a" ::= G "g_lead" + 14 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 14 &&? G "g_lead" + 14 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 15 ;;
     "$a" ::= G "g_lead" + 15 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 15 &&? G "g_lead" + 15 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 16 ;;
     "$a" ::= G "g_lead" + 16 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 16 &&? G "g_lead" + 16 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 17 ;;
     "$a" ::= G "g_lead" + 17 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 17 &&? G "g_lead" + 17 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 18 ;;
     "$a" ::= G "g_lead" + 18 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 18 &&? G "g_lead" + 18 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 19 ;;
     "$a" ::= G "g_lead" + 19 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 19 &&? G "g_lead" + 19 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 20 ;;
     "$a" ::= G "g_lead" + 20 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 20 &&? G "g_lead" + 20 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 21 ;;
     "$a" ::= G "g_lead" + 21 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 21 &&? G "g_lead" + 21 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 22 ;;
     "$a" ::= G "g_lead" + 22 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 22 &&? G "g_lead" + 22 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 23 ;;
     "$a" ::= G "g_lead" + 23 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 23 &&? G "g_lead" + 23 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 24 ;;
     "$a" ::= G "g_lead" + 24 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 24 &&? G "g_lead" + 24 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 25 ;;
     "$a" ::= G "g_lead" + 25 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 25 &&? G "g_lead" + 25 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 26 ;;
     "$a" ::= G "g_lead" + 26 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 26 &&? G "g_lead" + 26 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 27 ;;
     "$a" ::= G "g_lead" + 27 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 27 &&? G "g_lead" + 27 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 28 ;;
     "$a" ::= G "g_lead" + 28 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 28 &&? G "g_lead" + 28 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 29 ;;
     "$a" ::= G "g_lead" + 29 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 29 &&? G "g_lead" + 29 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 30 ;;
     "$a" ::= G "g_lead" + 30 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 30 &&? G "g_lead" + 30 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 31 ;;
     "$a" ::= G "g_lead" + 31 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 31 &&? G "g_lead" + 31 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_lead" + 33 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 33 &&? G "g_lead" + 33 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_lead" + 34 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 34 &&? G "g_lead" + 34 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_lead" + 35 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 35 &&? G "g_lead" + 35 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_lead" + 36 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 36 &&? G "g_lead" + 36 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_lead" + 37 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 37 &&? G "g_lead" + 37 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_lead" + 38 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 38 &&? G "g_lead" + 38 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 7 ;;
     "$a" ::= G "g_lead" + 39 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 39 &&? G "g_lead" + 39 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_lead" + 40 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 40 &&? G "g_lead" + 40 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 9 ;;
     "$a" ::= G "g_lead" + 41 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 41 &&? G "g_lead" + 41 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_lead" + 42 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 42 &&? G "g_lead" + 42 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 11 ;;
     "$a" ::= G "g_lead" + 43 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 43 &&? G "g_lead" + 43 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_lead" + 44 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 44 &&? G "g_lead" + 44 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 13 ;;
     "$a" ::= G "g_lead" + 45 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 45 &&? G "g_lead" + 45 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 14 ;;
     "$a" ::= G "g_lead" + 46 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 46 &&? G "g_lead" + 46 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 15 ;;
     "$a" ::= G "g_lead" + 47 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 47 &&? G "g_lead" + 47 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_lead" + 49 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 49 &&? G "g_lead" + 49 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_lead" + 50 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 50 &&? G "g_lead" + 50 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_lead" + 51 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 51 &&? G "g_lead" + 51 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_lead" + 52 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 52 &&? G "g_lead" + 52 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_lead" + 53 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 53 &&? G "g_lead" + 53 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_lead" + 54 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 54 &&? G "g_lead" + 54 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 7 ;;
     "$a" ::= G "g_lead" + 55 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 55 &&? G "g_lead" + 55 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_lead" + 57 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 57 &&? G "g_lead" + 57 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_lead" + 58 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 58 &&? G "g_lead" + 58 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_lead" + 59 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 59 &&? G "g_lead" + 59 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_lead" + 61 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 61 &&? G "g_lead" + 61 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   IF (G "$n" <? 1) (
     G "h_short" ::= 1) (
     CALL "alloca" [56] ;;
     (G "h_m" ::= G "ret_alloca" + 0 ;;
      G "h_m$b" ::= G "ret_alloca$b" ;;
      G "h_m$e" ::= G "ret_alloca$e") ;;
     CALL "memset" [G "h_m" + 0, G "h_m$b", G "h_m$e", 0, 56] ;;
     ("$v" ::= 8194 ;;
      "$a" ::= G "h_m" + 20 ;;
      ASSERT (G "h_m$b" <=? G "h_m" + 20 &&? G "h_m" + 20 + 2 <=? G "h_m$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("s" ::= G "$in" + 1 ;;
      "s$b" ::= G "$in$b" ;;
      "s$e" ::= G "$in$e") ;;
     ("$v" ::= V "s" ;;
      "$a" ::= G "h_m" + 8 ;;
      ASSERT (G "h_m$b" <=? G "h_m" + 8 &&? G "h_m" + 8 + 8 <=? G "h_m$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "s$b" ;;
      "mend"⟦V "$a"⟧ ::= V "s$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     "len" ::= BV.cast 32 (G "$n" - 1) ;;
     WHEN (V "len" >=? 2147483648) ("len" ::= V "len" - 4294967296) ;;
     ("$v" ::= V "len" ;;
      "$a" ::= G "h_m" + 16 ;;
      ASSERT (G "h_m$b" <=? G "h_m" + 16 &&? G "h_m" + 16 + 4 <=? G "h_m$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (BV.band 32 (V "t") 1 !=? 0) (
       "$v" ::= 3 ;;
       "$a" ::= G "h_m" + 22 ;;
       ASSERT (G "h_m$b" <=? G "h_m" + 22 &&? G "h_m" + 22 + 1 <=? G "h_m$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) (
       "$v" ::= 2 ;;
       "$a" ::= G "h_m" + 22 ;;
       ASSERT (G "h_m$b" <=? G "h_m" + 22 &&? G "h_m" + 22 + 1 <=? G "h_m$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
     CALL "recode" [G "h_m" + 0, G "h_m$b", G "h_m$e", 1] ;;
     G "h_rc" ::= G "ret_recode")) ;;
  G "stk_top" ::= V "$sp"

def recodeBody : Cmd :=
  ("$a" ::= V "m" + 22 ;;
   ASSERT (V "m$b" <=? V "m" + 22 &&? V "m" + 22 + 1 <=? V "m$e") ;;
   "e" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "e" !=? 1 &&? V "want" !=? 1) (
    CALL "value_own" [V "m" + 0, V "m$b", V "m$e"] ;;
    "rc" ::= G "ret_value_own" ;;
    WHEN (V "rc" !=? 0) (
      G "ret_recode" ::= 7 ;;
      RET) ;;
    ("$a" ::= V "m" + 8 ;;
     ASSERT (V "m$b" <=? V "m" + 8 &&? V "m" + 8 + 8 <=? V "m$e") ;;
     "zi" ::= A "mem" (V "$a") ;;
     "zi$b" ::= A "mbase" (V "$a") ;;
     "zi$e" ::= A "mend" (V "$a")) ;;
    (("$a" ::= V "m" + 16 ;;
      ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 4 <=? V "m$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "k" >=? 2147483648) ("k" ::= V "k" - 4294967296)) ;;
    "k" ::= BV.band 32 (V "k") 4294967294 ;;
    WHEN (V "k" >=? 2147483648) ("k" ::= V "k" - 4294967296) ;;
    ("zt" ::= V "zi" + V "k" ;;
     "zt$b" ::= V "zi$b" ;;
     "zt$e" ::= V "zi$e") ;;
    WHILE (V "zi" <? V "zt") (
      ("$a" ::= V "zi" + 0 ;;
       ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= V "zi" + 1 ;;
       ASSERT (V "zi$b" <=? V "zi" + 1 &&? V "zi" + 1 + 1 <=? V "zi$e") ;;
       "b" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "b" ;;
       "$a" ::= V "zi" + 0 ;;
       ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("zi" ::= V "zi" + 1 ;;
       "zi$b" ::= V "zi$b" ;;
       "zi$e" ::= V "zi$e") ;;
      ("$v" ::= V "t" ;;
       "$a" ::= V "zi" + 0 ;;
       ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "zi" ::= V "zi" + 1 ;;
      "zi$b" ::= V "zi$b" ;;
      "zi$e" ::= V "zi$e") ;;
    ("$v" ::= V "want" ;;
     "$a" ::= V "m" + 22 ;;
     ASSERT (V "m$b" <=? V "m" + 22 &&? V "m" + 22 + 1 <=? V "m$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_recode" ::= 0 ;;
    RET) ;;
  IF (V "want" ==? 1) (
    (("$a" ::= V "m" + 16 ;;
      ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 4 <=? V "m$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "k" >=? 2147483648) ("k" ::= V "k" - 4294967296)) ;;
    ("$v" ::= BV.band 32 (V "k") 4294967294 ;;
     "$a" ::= V "m" + 16 ;;
     ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 4 <=? V "m$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    (("$a" ::= V "m" + 16 ;;
      ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 4 <=? V "m$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "k" >=? 2147483648) ("k" ::= V "k" - 4294967296)) ;;
    "len" ::= 2 * V "k" + 1) (
    (("$a" ::= V "m" + 16 ;;
      ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 4 <=? V "m$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "k" >=? 2147483648) ("k" ::= V "k" - 4294967296)) ;;
    "len" ::= 2 * V "k" + 2) ;;
  ("$a" ::= V "m" + 8 ;;
   ASSERT (V "m$b" <=? V "m" + 8 &&? V "m" + 8 + 8 <=? V "m$e") ;;
   "zi" ::= A "mem" (V "$a") ;;
   "zi$b" ::= A "mbase" (V "$a") ;;
   "zi$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "m" + 16 ;;
    ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 4 <=? V "m$e") ;;
    "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "k" >=? 2147483648) ("k" ::= V "k" - 4294967296)) ;;
  ("zt" ::= V "zi" + V "k" ;;
   "zt$b" ::= V "zi$b" ;;
   "zt$e" ::= V "zi$e") ;;
  ("$a" ::= V "m" + 24 ;;
   ASSERT (V "m$b" <=? V "m" + 24 &&? V "m" + 24 + 8 <=? V "m$e") ;;
   "q" ::= A "mem" (V "$a") ;;
   "q$b" ::= A "mbase" (V "$a") ;;
   "q$e" ::= A "mend" (V "$a")) ;;
  CALL "conn_alloc" [V "q" + 0, V "q$b", V "q$e", BV.cast 64 (V "len")] ;;
  ("zo" ::= G "ret_conn_alloc" + 0 ;;
   "zo$b" ::= G "ret_conn_alloc$b" ;;
   "zo$e" ::= G "ret_conn_alloc$e") ;;
  WHEN (V "zo" ==? 0) (
    G "ret_recode" ::= 7 ;;
    RET) ;;
  ("z" ::= V "zo" + 0 ;;
   "z$b" ::= V "zo$b" ;;
   "z$e" ::= V "zo$e") ;;
  ("$a" ::= V "m" + 22 ;;
   ASSERT (V "m$b" <=? V "m" + 22 &&? V "m" + 22 + 1 <=? V "m$e") ;;
   "e" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "e" ==? 1) (
    IF (V "want" ==? 2) (
      WHILE (V "zi" <? V "zt") (
        (("$a" ::= V "zi" + 0 ;;
          ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("zi" ::= V "zi" + 1 ;;
          "zi$b" ::= V "zi$b" ;;
          "zi$e" ::= V "zi$e") ;;
         WHEN (V "c" >=? 192) (
           ("$a" ::= G "g_lead" + (V "c" - 192) ;;
            ASSERT (G "g_lead$b" <=? G "g_lead" + (V "c" - 192) &&? G "g_lead" + (V "c" - 192) + 1 <=? G "g_lead$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           "go" ::= 1 ;;
           WHILE (V "go" ==? 1) (
             IF (V "zi" <? V "zt") (
               ("$a" ::= V "zi" + 0 ;;
                ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
                "b" ::= A "mem" (V "$a") + 256 * 0) ;;
               IF (BV.band 32 (V "b") 192 ==? 128) (
                 ("$a" ::= V "zi" + 0 ;;
                  ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
                  "b" ::= A "mem" (V "$a") + 256 * 0) ;;
                 ("zi" ::= V "zi" + 1 ;;
                  "zi$b" ::= V "zi$b" ;;
                  "zi$e" ::= V "zi$e") ;;
                 "c" ::= BV.add 32 (BV.shl 32 (V "c") 6) (BV.band 32 63 (V "b"))) (
                 "go" ::= 0)) (
               "go" ::= 0)) ;;
           WHEN (V "c" <? 128 ||? BV.band 32 (V "c") 4294965248 ==? 55296) ("c" ::= 65533))) ;;
        IF (V "c" <=? 65535) (
          (("$v" ::= BV.band 32 (V "c") 255 ;;
            "$a" ::= V "z" + 0 ;;
            ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "z" ::= V "z" + 1 ;;
           "z$b" ::= V "z$b" ;;
           "z$e" ::= V "z$e") ;;
          ("$v" ::= BV.band 32 (BV.lshr 32 (V "c") 8) 255 ;;
           "$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "z" ::= V "z" + 1 ;;
          "z$b" ::= V "z$b" ;;
          "z$e" ::= V "z$e") (
          (("$v" ::= BV.add 32 (BV.band 32 (BV.lshr 32 (V "c") 10) 63) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 65536) 10) 192) ;;
            "$a" ::= V "z" + 0 ;;
            ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "z" ::= V "z" + 1 ;;
           "z$b" ::= V "z$b" ;;
           "z$e" ::= V "z$e") ;;
          (("$v" ::= BV.add 32 216 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 65536) 18) 3) ;;
            "$a" ::= V "z" + 0 ;;
            ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "z" ::= V "z" + 1 ;;
           "z$b" ::= V "z$b" ;;
           "z$e" ::= V "z$e") ;;
          (("$v" ::= BV.band 32 (V "c") 255 ;;
            "$a" ::= V "z" + 0 ;;
            ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "z" ::= V "z" + 1 ;;
           "z$b" ::= V "z$b" ;;
           "z$e" ::= V "z$e") ;;
          ("$v" ::= BV.add 32 220 (BV.band 32 (BV.lshr 32 (V "c") 8) 3) ;;
           "$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "z" ::= V "z" + 1 ;;
          "z$b" ::= V "z$b" ;;
          "z$e" ::= V "z$e"))) (
      WHILE (V "zi" <? V "zt") (
        (("$a" ::= V "zi" + 0 ;;
          ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("zi" ::= V "zi" + 1 ;;
          "zi$b" ::= V "zi$b" ;;
          "zi$e" ::= V "zi$e") ;;
         WHEN (V "c" >=? 192) (
           ("$a" ::= G "g_lead" + (V "c" - 192) ;;
            ASSERT (G "g_lead$b" <=? G "g_lead" + (V "c" - 192) &&? G "g_lead" + (V "c" - 192) + 1 <=? G "g_lead$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           "go" ::= 1 ;;
           WHILE (V "go" ==? 1) (
             IF (V "zi" <? V "zt") (
               ("$a" ::= V "zi" + 0 ;;
                ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
                "b" ::= A "mem" (V "$a") + 256 * 0) ;;
               IF (BV.band 32 (V "b") 192 ==? 128) (
                 ("$a" ::= V "zi" + 0 ;;
                  ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
                  "b" ::= A "mem" (V "$a") + 256 * 0) ;;
                 ("zi" ::= V "zi" + 1 ;;
                  "zi$b" ::= V "zi$b" ;;
                  "zi$e" ::= V "zi$e") ;;
                 "c" ::= BV.add 32 (BV.shl 32 (V "c") 6) (BV.band 32 63 (V "b"))) (
                 "go" ::= 0)) (
               "go" ::= 0)) ;;
           WHEN (V "c" <? 128 ||? BV.band 32 (V "c") 4294965248 ==? 55296) ("c" ::= 65533))) ;;
        IF (V "c" <=? 65535) (
          (("$v" ::= BV.band 32 (BV.lshr 32 (V "c") 8) 255 ;;
            "$a" ::= V "z" + 0 ;;
            ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "z" ::= V "z" + 1 ;;
           "z$b" ::= V "z$b" ;;
           "z$e" ::= V "z$e") ;;
          ("$v" ::= BV.band 32 (V "c") 255 ;;
           "$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "z" ::= V "z" + 1 ;;
          "z$b" ::= V "z$b" ;;
          "z$e" ::= V "z$e") (
          (("$v" ::= BV.add 32 216 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 65536) 18) 3) ;;
            "$a" ::= V "z" + 0 ;;
            ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "z" ::= V "z" + 1 ;;
           "z$b" ::= V "z$b" ;;
           "z$e" ::= V "z$e") ;;
          (("$v" ::= BV.add 32 (BV.band 32 (BV.lshr 32 (V "c") 10) 63) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "c") 65536) 10) 192) ;;
            "$a" ::= V "z" + 0 ;;
            ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "z" ::= V "z" + 1 ;;
           "z$b" ::= V "z$b" ;;
           "z$e" ::= V "z$e") ;;
          (("$v" ::= BV.add 32 220 (BV.band 32 (BV.lshr 32 (V "c") 8) 3) ;;
            "$a" ::= V "z" + 0 ;;
            ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "z" ::= V "z" + 1 ;;
           "z$b" ::= V "z$b" ;;
           "z$e" ::= V "z$e") ;;
          ("$v" ::= BV.band 32 (V "c") 255 ;;
           "$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "z" ::= V "z" + 1 ;;
          "z$b" ::= V "z$b" ;;
          "z$e" ::= V "z$e"))) ;;
    ("$v" ::= BV.cast 32 (V "z" - V "zo") ;;
     "$a" ::= V "m" + 16 ;;
     ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 4 <=? V "m$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "z" + 0 ;;
     ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "z" ::= V "z" + 1 ;;
    "z$b" ::= V "z$b" ;;
    "z$e" ::= V "z$e") (
    ("$a" ::= V "m" + 22 ;;
     ASSERT (V "m$b" <=? V "m" + 22 &&? V "m" + 22 + 1 <=? V "m$e") ;;
     "e" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "e" ==? 2) (
      WHILE (V "zi" <? V "zt") (
        (("$a" ::= V "zi" + 0 ;;
          ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("zi" ::= V "zi" + 1 ;;
          "zi$b" ::= V "zi$b" ;;
          "zi$e" ::= V "zi$e") ;;
         ("$a" ::= V "zi" + 0 ;;
          ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
          "b" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("zi" ::= V "zi" + 1 ;;
          "zi$b" ::= V "zi$b" ;;
          "zi$e" ::= V "zi$e") ;;
         "c" ::= BV.add 32 (V "c") (BV.shl 32 (V "b") 8)) ;;
        WHEN (V "c" >=? 55296 &&? V "c" <? 57344) (
          WHEN (V "zi" <? V "zt") (
            (("$a" ::= V "zi" + 0 ;;
              ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
              "c2" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("zi" ::= V "zi" + 1 ;;
              "zi$b" ::= V "zi$b" ;;
              "zi$e" ::= V "zi$e") ;;
             ("$a" ::= V "zi" + 0 ;;
              ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
              "b" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("zi" ::= V "zi" + 1 ;;
              "zi$b" ::= V "zi$b" ;;
              "zi$e" ::= V "zi$e") ;;
             "c2" ::= BV.add 32 (V "c2") (BV.shl 32 (V "b") 8)) ;;
            "c" ::= BV.add 32 (BV.add 32 (BV.band 32 (V "c2") 1023) (BV.shl 32 (BV.band 32 (V "c") 63) 10)) (BV.shl 32 (BV.add 32 (BV.band 32 (V "c") 960) 64) 10))) ;;
        IF (V "c" <? 128) (
          ("$v" ::= BV.band 32 (V "c") 255 ;;
           "$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "z" ::= V "z" + 1 ;;
          "z$b" ::= V "z$b" ;;
          "z$e" ::= V "z$e") (
          IF (V "c" <? 2048) (
            (("$v" ::= 192 + BV.band 32 (BV.lshr 32 (V "c") 6) 31 ;;
              "$a" ::= V "z" + 0 ;;
              ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             "z" ::= V "z" + 1 ;;
             "z$b" ::= V "z$b" ;;
             "z$e" ::= V "z$e") ;;
            ("$v" ::= 128 + BV.band 32 (V "c") 63 ;;
             "$a" ::= V "z" + 0 ;;
             ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "z" ::= V "z" + 1 ;;
            "z$b" ::= V "z$b" ;;
            "z$e" ::= V "z$e") (
            IF (V "c" <? 65536) (
              (("$v" ::= 224 + BV.band 32 (BV.lshr 32 (V "c") 12) 15 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              (("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "c") 6) 63 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              ("$v" ::= 128 + BV.band 32 (V "c") 63 ;;
               "$a" ::= V "z" + 0 ;;
               ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "z" ::= V "z" + 1 ;;
              "z$b" ::= V "z$b" ;;
              "z$e" ::= V "z$e") (
              (("$v" ::= 240 + BV.band 32 (BV.lshr 32 (V "c") 18) 7 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              (("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "c") 12) 63 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              (("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "c") 6) 63 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              ("$v" ::= 128 + BV.band 32 (V "c") 63 ;;
               "$a" ::= V "z" + 0 ;;
               ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "z" ::= V "z" + 1 ;;
              "z$b" ::= V "z$b" ;;
              "z$e" ::= V "z$e"))))) (
      WHILE (V "zi" <? V "zt") (
        (("$a" ::= V "zi" + 0 ;;
          ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
          "b" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("zi" ::= V "zi" + 1 ;;
          "zi$b" ::= V "zi$b" ;;
          "zi$e" ::= V "zi$e") ;;
         "c" ::= BV.shl 32 (V "b") 8 ;;
         ("$a" ::= V "zi" + 0 ;;
          ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
          "b" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("zi" ::= V "zi" + 1 ;;
          "zi$b" ::= V "zi$b" ;;
          "zi$e" ::= V "zi$e") ;;
         "c" ::= BV.add 32 (V "c") (V "b")) ;;
        WHEN (V "c" >=? 55296 &&? V "c" <? 57344) (
          WHEN (V "zi" <? V "zt") (
            (("$a" ::= V "zi" + 0 ;;
              ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
              "b" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("zi" ::= V "zi" + 1 ;;
              "zi$b" ::= V "zi$b" ;;
              "zi$e" ::= V "zi$e") ;;
             "c2" ::= BV.shl 32 (V "b") 8 ;;
             ("$a" ::= V "zi" + 0 ;;
              ASSERT (V "zi$b" <=? V "zi" + 0 &&? V "zi" + 0 + 1 <=? V "zi$e") ;;
              "b" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("zi" ::= V "zi" + 1 ;;
              "zi$b" ::= V "zi$b" ;;
              "zi$e" ::= V "zi$e") ;;
             "c2" ::= BV.add 32 (V "c2") (V "b")) ;;
            "c" ::= BV.add 32 (BV.add 32 (BV.band 32 (V "c2") 1023) (BV.shl 32 (BV.band 32 (V "c") 63) 10)) (BV.shl 32 (BV.add 32 (BV.band 32 (V "c") 960) 64) 10))) ;;
        IF (V "c" <? 128) (
          ("$v" ::= BV.band 32 (V "c") 255 ;;
           "$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "z" ::= V "z" + 1 ;;
          "z$b" ::= V "z$b" ;;
          "z$e" ::= V "z$e") (
          IF (V "c" <? 2048) (
            (("$v" ::= 192 + BV.band 32 (BV.lshr 32 (V "c") 6) 31 ;;
              "$a" ::= V "z" + 0 ;;
              ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             "z" ::= V "z" + 1 ;;
             "z$b" ::= V "z$b" ;;
             "z$e" ::= V "z$e") ;;
            ("$v" ::= 128 + BV.band 32 (V "c") 63 ;;
             "$a" ::= V "z" + 0 ;;
             ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "z" ::= V "z" + 1 ;;
            "z$b" ::= V "z$b" ;;
            "z$e" ::= V "z$e") (
            IF (V "c" <? 65536) (
              (("$v" ::= 224 + BV.band 32 (BV.lshr 32 (V "c") 12) 15 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              (("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "c") 6) 63 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              ("$v" ::= 128 + BV.band 32 (V "c") 63 ;;
               "$a" ::= V "z" + 0 ;;
               ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "z" ::= V "z" + 1 ;;
              "z$b" ::= V "z$b" ;;
              "z$e" ::= V "z$e") (
              (("$v" ::= 240 + BV.band 32 (BV.lshr 32 (V "c") 18) 7 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              (("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "c") 12) 63 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              (("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "c") 6) 63 ;;
                "$a" ::= V "z" + 0 ;;
                ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "z" ::= V "z" + 1 ;;
               "z$b" ::= V "z$b" ;;
               "z$e" ::= V "z$e") ;;
              ("$v" ::= 128 + BV.band 32 (V "c") 63 ;;
               "$a" ::= V "z" + 0 ;;
               ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "z" ::= V "z" + 1 ;;
              "z$b" ::= V "z$b" ;;
              "z$e" ::= V "z$e"))))) ;;
    "$v" ::= BV.cast 32 (V "z" - V "zo") ;;
    "$a" ::= V "m" + 16 ;;
    ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "z" + 0 ;;
   ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "m" + 20 ;;
   ASSERT (V "m$b" <=? V "m" + 20 &&? V "m" + 20 + 2 <=? V "m$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "c" ::= BV.bor 32 514 (BV.band 32 (V "f") 2111) ;;
  CALL "value_release" [V "m" + 0, V "m$b", V "m$e"] ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "m" + 20 ;;
   ASSERT (V "m$b" <=? V "m" + 20 &&? V "m" + 20 + 2 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= V "want" ;;
   "$a" ::= V "m" + 22 ;;
   ASSERT (V "m$b" <=? V "m" + 22 &&? V "m" + 22 + 1 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= V "zo" ;;
   "$a" ::= V "m" + 8 ;;
   ASSERT (V "m$b" <=? V "m" + 8 &&? V "m" + 8 + 8 <=? V "m$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "zo$b" ;;
   "mend"⟦V "$a"⟧ ::= V "zo$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "m" + 8 ;;
   ASSERT (V "m$b" <=? V "m" + 8 &&? V "m" + 8 + 8 <=? V "m$e") ;;
   "q" ::= A "mem" (V "$a") ;;
   "q$b" ::= A "mbase" (V "$a") ;;
   "q$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "q" ;;
   "$a" ::= V "m" + 40 ;;
   ASSERT (V "m$b" <=? V "m" + 40 &&? V "m" + 40 + 8 <=? V "m$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "q$b" ;;
   "mend"⟦V "$a"⟧ ::= V "q$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "m" + 24 ;;
   ASSERT (V "m$b" <=? V "m" + 24 &&? V "m" + 24 + 8 <=? V "m$e") ;;
   "q" ::= A "mem" (V "$a") ;;
   "q$b" ::= A "mbase" (V "$a") ;;
   "q$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "m" + 8 ;;
   ASSERT (V "m$b" <=? V "m" + 8 &&? V "m" + 8 + 8 <=? V "m$e") ;;
   "r" ::= A "mem" (V "$a") ;;
   "r$b" ::= A "mbase" (V "$a") ;;
   "r$e" ::= A "mend" (V "$a")) ;;
  CALL "conn_size" [V "q" + 0, V "q$b", V "q$e", V "r" + 0, V "r$b", V "r$e"] ;;
  ("$v" ::= G "ret_conn_size" ;;
   "$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_recode" ::= 0 ;;
  RET

def conn_allocBody : Cmd :=
  IF (V "k" ==? 0 ||? V "k" >? 2147483391) (
    G "ret_conn_alloc" ::= 0 ;;
    G "ret_conn_alloc$b" ::= 0 ;;
    G "ret_conn_alloc$e" ::= 0) (
    CALL "malloc" [V "k"] ;;
    G "ret_conn_alloc" ::= G "ret_malloc" + 0 ;;
    G "ret_conn_alloc$b" ::= G "ret_malloc$b" ;;
    G "ret_conn_alloc$e" ::= G "ret_malloc$e")

def conn_sizeBody : Cmd :=
  G "ret_conn_size" ::= V "p$e" - V "p" ;;
  RET

def value_releaseBody : Cmd :=
  ("$a" ::= V "m" + 20 ;;
   ASSERT (V "m$b" <=? V "m" + 20 &&? V "m" + 20 + 2 <=? V "m$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (BV.band 32 (V "f") 36864 !=? 0) (
    STOP) (
    (("$a" ::= V "m" + 32 ;;
      ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "k" >=? 2147483648) ("k" ::= V "k" - 4294967296)) ;;
    WHEN (V "k" !=? 0) STOP)

def value_ownBody : Cmd :=
  STOP

/-- Converts the input after its first byte with `recode` of
the library code, from the 16-bit encoding, low byte first or high byte first as the first input byte is even or odd, to the 8-bit one. The value record is a zeroed local of the
harness holding the text as static (flags 0x2002), its length the remaining
byte count as an `int`, and no connection. An empty input makes no call. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_read_char" : GVar), ("ret_put_char" : GVar), ("ret_recode" : GVar), ("ret_conn_size" : GVar), ("ret_value_own" : GVar), ("g_lead" : GVar), ("g_lead$b" : GVar), ("g_lead$e" : GVar), ("ret_conn_alloc" : GVar), ("ret_conn_alloc$b" : GVar), ("ret_conn_alloc$e" : GVar), ("h_short" : GVar), ("h_rc" : GVar), ("h_m" : GVar), ("h_m$b" : GVar), ("h_m$e" : GVar)]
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
    (("main", proc [] ["t", "len", "want", "s", "s$b", "s$e", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("recode", proc ["m", "m$b", "m$e", "want"] [("len" : Var), ("c" : Var), ("c2" : Var), ("b" : Var), ("t" : Var), ("go" : Var), ("rc" : Var), ("e" : Var), ("k" : Var), ("f" : Var), ("zo" : Var), ("zo$b" : Var), ("zo$e" : Var), ("zi" : Var), ("zi$b" : Var), ("zi$e" : Var), ("zt" : Var), ("zt$b" : Var), ("zt$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("$a" : Var), ("$v" : Var)] recodeBody) : PName × Proc),
    (("conn_alloc", proc ["c", "c$b", "c$e", "k"] ["$a", "$v"] conn_allocBody) : PName × Proc),
    (("conn_size", proc ["c", "c$b", "c$e", "p", "p$b", "p$e"] ["$a", "$v"] conn_sizeBody) : PName × Proc),
    (("value_release", proc ["m", "m$b", "m$e"] ["f", "k", "$a", "$v"] value_releaseBody) : PName × Proc),
    (("value_own", proc ["m", "m$b", "m$e"] ["$a", "$v"] value_ownBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T713
