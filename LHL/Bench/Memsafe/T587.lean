/-
  memsafe benchmark `memsafe_587`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T587Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND blessing
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T587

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
   CALL "malloc" [BV.add 64 (G "$n") 1] ;;
   (G "h_z" ::= G "ret_malloc" + 0 ;;
    G "h_z$b" ::= G "ret_malloc$b" ;;
    G "h_z$e" ::= G "ret_malloc$e") ;;
   CALL "malloc" [BV.mul 64 4 (G "$n")] ;;
   (G "h_out" ::= G "ret_malloc" + 0 ;;
    G "h_out$b" ::= G "ret_malloc$b" ;;
    G "h_out$e" ::= G "ret_malloc$e") ;;
   IF (G "h_z" ==? 0 ||? G "h_out" ==? 0) (
     G "h_nomem" ::= 1) (
     CALL "memcpy" [G "h_z" + 0, G "h_z$b", G "h_z$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "h_z" + G "$n" ;;
      ASSERT (G "h_z$b" <=? G "h_z" + G "$n" &&? G "h_z" + G "$n" + 1 <=? G "h_z$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     CALL "alloca" [8] ;;
     (G "h_pp" ::= G "ret_alloca" + 0 ;;
      G "h_pp$b" ::= G "ret_alloca$b" ;;
      G "h_pp$e" ::= G "ret_alloca$e") ;;
     ("$v" ::= G "h_z" ;;
      "$a" ::= G "h_pp" + 0 ;;
      ASSERT (G "h_pp$b" <=? G "h_pp" + 0 &&? G "h_pp" + 0 + 8 <=? G "h_pp$e") ;;
      "mbase"⟦V "$a"⟧ ::= G "h_z$b" ;;
      "mend"⟦V "$a"⟧ ::= G "h_z$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     G "h_m" ::= 0 ;;
     G "h_count" ::= 0 ;;
     ("$a" ::= G "h_pp" + 0 ;;
      ASSERT (G "h_pp$b" <=? G "h_pp" + 0 &&? G "h_pp" + 0 + 8 <=? G "h_pp$e") ;;
      G "h_t" ::= A "mem" (V "$a") ;;
      G "h_t$b" ::= A "mbase" (V "$a") ;;
      G "h_t$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= G "h_t" + 0 ;;
      ASSERT (G "h_t$b" <=? G "h_t" + 0 &&? G "h_t" + 0 + 1 <=? G "h_t$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHILE (V "c" !=? 0) (
       CALL "read_char" [G "h_pp" + 0, G "h_pp$b", G "h_pp$e"] ;;
       "ch" ::= G "ret_read_char" ;;
       CALL "put_char" [G "h_out" + G "h_m", G "h_out$b", G "h_out$e", V "ch"] ;;
       G "h_m" ::= BV.add 64 (G "h_m") (G "ret_put_char") ;;
       G "h_count" ::= BV.add 64 (G "h_count") 1 ;;
       ("$a" ::= G "h_pp" + 0 ;;
        ASSERT (G "h_pp$b" <=? G "h_pp" + 0 &&? G "h_pp" + 0 + 8 <=? G "h_pp$e") ;;
        G "h_t" ::= A "mem" (V "$a") ;;
        G "h_t$b" ::= A "mbase" (V "$a") ;;
        G "h_t$e" ::= A "mend" (V "$a")) ;;
       "$a" ::= G "h_t" + 0 ;;
       ASSERT (G "h_t$b" <=? G "h_t" + 0 &&? G "h_t" + 0 + 1 <=? G "h_t$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= G "h_pp" + 0 ;;
      ASSERT (G "h_pp$b" <=? G "h_pp" + 0 &&? G "h_pp" + 0 + 8 <=? G "h_pp$e") ;;
      G "h_t" ::= A "mem" (V "$a") ;;
      G "h_t$b" ::= A "mbase" (V "$a") ;;
      G "h_t$e" ::= A "mend" (V "$a")) ;;
     G "h_used" ::= G "h_t" - G "h_z")) ;;
  G "stk_top" ::= V "$sp"

def read_charBody : Cmd :=
  (("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
    "t" ::= A "mem" (V "$a") ;;
    "t$b" ::= A "mbase" (V "$a") ;;
    "t$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "t" + 0 ;;
    ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 1 <=? V "t$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("t" ::= V "t" + 1 ;;
    "t$b" ::= V "t$b" ;;
    "t$e" ::= V "t$e") ;;
   "$v" ::= V "t" ;;
   "$a" ::= V "pp" + 0 ;;
   ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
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
  "c" ::= V "b" ;;
  WHEN (V "c" >=? 192) (
    ("$a" ::= G "g_lead" + (V "c" - 192) ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + (V "c" - 192) &&? G "g_lead" + (V "c" - 192) + 1 <=? G "g_lead$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    (("$a" ::= V "pp" + 0 ;;
      ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     "$a" ::= V "t" + 0 ;;
     ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 1 <=? V "t$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHILE (BV.band 32 (V "b") 192 ==? 128) (
      (("$a" ::= V "pp" + 0 ;;
        ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
        "t" ::= A "mem" (V "$a") ;;
        "t$b" ::= A "mbase" (V "$a") ;;
        "t$e" ::= A "mend" (V "$a")) ;;
       ("$a" ::= V "t" + 0 ;;
        ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 1 <=? V "t$e") ;;
        "b" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("t" ::= V "t" + 1 ;;
        "t$b" ::= V "t$b" ;;
        "t$e" ::= V "t$e") ;;
       "$v" ::= V "t" ;;
       "$a" ::= V "pp" + 0 ;;
       ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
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
      "c" ::= BV.add 32 (BV.shl 32 (V "c") 6) (BV.band 32 63 (V "b")) ;;
      ("$a" ::= V "pp" + 0 ;;
       ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
       "t" ::= A "mem" (V "$a") ;;
       "t$b" ::= A "mbase" (V "$a") ;;
       "t$e" ::= A "mend" (V "$a")) ;;
      "$a" ::= V "t" + 0 ;;
      ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 1 <=? V "t$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" <? 128 ||? BV.band 32 (V "c") 4294965248 ==? 55296) ("c" ::= 65533)) ;;
  G "ret_read_char" ::= V "c" ;;
  RET

def put_charBody : Cmd :=
  WHEN (V "v" <? 128) (
    ("$v" ::= BV.band 32 (V "v") 255 ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_put_char" ::= 1 ;;
    RET) ;;
  WHEN (V "v" <? 2048) (
    ("$v" ::= 192 + BV.band 32 (BV.lshr 32 (V "v") 6) 31 ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
     "$a" ::= V "out" + 1 ;;
     ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_put_char" ::= 2 ;;
    RET) ;;
  WHEN (V "v" <? 65536) (
    ("$v" ::= 224 + BV.band 32 (BV.lshr 32 (V "v") 12) 15 ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 6) 63 ;;
     "$a" ::= V "out" + 1 ;;
     ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
     "$a" ::= V "out" + 2 ;;
     ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_put_char" ::= 3 ;;
    RET) ;;
  ("$v" ::= 240 + BV.band 32 (BV.lshr 32 (V "v") 18) 7 ;;
   "$a" ::= V "out" + 0 ;;
   ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 12) 63 ;;
   "$a" ::= V "out" + 1 ;;
   ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 6) 63 ;;
   "$a" ::= V "out" + 2 ;;
   ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
   "$a" ::= V "out" + 3 ;;
   ASSERT (V "out$b" <=? V "out" + 3 &&? V "out" + 3 + 1 <=? V "out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_put_char" ::= 4 ;;
  RET

/-- Reads the characters of the input with `read_char` of the library code
and writes each again with `put_char`. The input is copied into a
zero-terminated buffer of `n + 1` bytes; the output buffer has `4 n` bytes;
both are checked for NULL. The text position is an address-taken local
pointer, read before every test of the loop. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_read_char" : GVar), ("ret_put_char" : GVar), ("ret_recode" : GVar), ("ret_conn_size" : GVar), ("ret_value_own" : GVar), ("g_lead" : GVar), ("g_lead$b" : GVar), ("g_lead$e" : GVar), ("ret_conn_alloc" : GVar), ("ret_conn_alloc$b" : GVar), ("ret_conn_alloc$e" : GVar), ("h_nomem" : GVar), ("h_m" : GVar), ("h_count" : GVar), ("h_used" : GVar), ("h_z" : GVar), ("h_z$b" : GVar), ("h_z$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_pp" : GVar), ("h_pp$b" : GVar), ("h_pp$e" : GVar), ("h_t" : GVar), ("h_t$b" : GVar), ("h_t$e" : GVar)]
  arrays := [("mem", G "mem_cap" + G "stk_cap"), ("mbase", G "mem_cap" + G "stk_cap"), ("mend", G "mem_cap" + G "stk_cap")]
  procs := [
    ("malloc", proc ["sz"] ["$a", "$v"] mallocBody),
    ("alloca", proc ["sz"] ["$a", "$v"] allocaBody),
    ("galloc", proc ["sz"] ["i", "$a", "$v"] gallocBody),
    ("calloc", proc ["n", "m"] ["sz", "i", "$a", "$v"] callocBody),
    ("free", proc ["p", "p$b", "p$e"] ["$a", "$v"] freeBody),
    ("realloc", proc ["p", "p$b", "p$e", "sz"] ["i", "k", "$a", "$v"] reallocBody),
    ("memcpy", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memcpyBody),
    ("memmove", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memmoveBody),
    ("memset", proc ["d", "d$b", "d$e", "c", "n"] ["i", "$a", "$v"] memsetBody),
    ("memcmp", proc ["a", "a$b", "a$e", "b", "b$b", "b$e", "n"] ["i", "r", "$a", "$v"] memcmpBody),
    ("strlen", proc ["s", "s$b", "s$e"] ["i", "c", "$a", "$v"] strlenBody),
    ("memchr", proc ["s", "s$b", "s$e", "c", "n"] ["i", "x", "go", "$a", "$v"] memchrBody),
    ("main", proc [] ["c", "ch", "$a", "$v", "$sp"] mainBody),
    ("read_char", proc ["pp", "pp$b", "pp$e"] ["c", "b", "t", "t$b", "t$e", "$a", "$v"] read_charBody),
    ("put_char", proc ["out", "out$b", "out$e", "v"] ["$a", "$v"] put_charBody)]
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

end LHL.Bench.Memsafe.T587
