/-
  memsafe benchmark `memsafe_247`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T247Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T247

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
   (CALL "galloc" [256] ;;
    (G "g_cls" ::= G "ret_galloc" + 0 ;;
     G "g_cls$b" ::= G "ret_galloc$b" ;;
     G "g_cls$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 68 ;;
     "$a" ::= G "g_cls" + 0 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 0 &&? G "g_cls" + 0 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 1 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 1 &&? G "g_cls" + 1 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 2 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 2 &&? G "g_cls" + 2 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 3 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 3 &&? G "g_cls" + 3 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 4 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 4 &&? G "g_cls" + 4 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 5 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 5 &&? G "g_cls" + 5 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 6 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 6 &&? G "g_cls" + 6 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 7 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 7 &&? G "g_cls" + 7 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 8 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 8 &&? G "g_cls" + 8 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_cls" + 9 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 9 &&? G "g_cls" + 9 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 69 ;;
     "$a" ::= G "g_cls" + 10 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 10 &&? G "g_cls" + 10 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 11 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 11 &&? G "g_cls" + 11 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 12 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 12 &&? G "g_cls" + 12 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 69 ;;
     "$a" ::= G "g_cls" + 13 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 13 &&? G "g_cls" + 13 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 14 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 14 &&? G "g_cls" + 14 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 15 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 15 &&? G "g_cls" + 15 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 16 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 16 &&? G "g_cls" + 16 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 17 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 17 &&? G "g_cls" + 17 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 18 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 18 &&? G "g_cls" + 18 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 19 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 19 &&? G "g_cls" + 19 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 20 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 20 &&? G "g_cls" + 20 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 21 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 21 &&? G "g_cls" + 21 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 22 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 22 &&? G "g_cls" + 22 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 23 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 23 &&? G "g_cls" + 23 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 24 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 24 &&? G "g_cls" + 24 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 25 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 25 &&? G "g_cls" + 25 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 26 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 26 &&? G "g_cls" + 26 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 27 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 27 &&? G "g_cls" + 27 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 28 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 28 &&? G "g_cls" + 28 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 29 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 29 &&? G "g_cls" + 29 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 30 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 30 &&? G "g_cls" + 30 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 31 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 31 &&? G "g_cls" + 31 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_cls" + 32 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 32 &&? G "g_cls" + 32 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 34 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 34 &&? G "g_cls" + 34 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 45 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 45 &&? G "g_cls" + 45 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 32 ;;
     "$a" ::= G "g_cls" + 47 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 47 &&? G "g_cls" + 47 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 48 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 48 &&? G "g_cls" + 48 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 49 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 49 &&? G "g_cls" + 49 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 50 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 50 &&? G "g_cls" + 50 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 51 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 51 &&? G "g_cls" + 51 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 52 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 52 &&? G "g_cls" + 52 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 53 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 53 &&? G "g_cls" + 53 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 54 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 54 &&? G "g_cls" + 54 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 55 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 55 &&? G "g_cls" + 55 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 56 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 56 &&? G "g_cls" + 56 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_cls" + 57 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 57 &&? G "g_cls" + 57 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 16 ;;
     "$a" ::= G "g_cls" + 91 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 91 &&? G "g_cls" + 91 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_cls" + 92 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 92 &&? G "g_cls" + 92 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 16 ;;
     "$a" ::= G "g_cls" + 123 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 123 &&? G "g_cls" + 123 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 128 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 128 &&? G "g_cls" + 128 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 129 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 129 &&? G "g_cls" + 129 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 130 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 130 &&? G "g_cls" + 130 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 131 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 131 &&? G "g_cls" + 131 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 132 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 132 &&? G "g_cls" + 132 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 133 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 133 &&? G "g_cls" + 133 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 134 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 134 &&? G "g_cls" + 134 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 135 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 135 &&? G "g_cls" + 135 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 136 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 136 &&? G "g_cls" + 136 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 137 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 137 &&? G "g_cls" + 137 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 138 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 138 &&? G "g_cls" + 138 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 139 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 139 &&? G "g_cls" + 139 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 140 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 140 &&? G "g_cls" + 140 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 141 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 141 &&? G "g_cls" + 141 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 142 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 142 &&? G "g_cls" + 142 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 143 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 143 &&? G "g_cls" + 143 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 144 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 144 &&? G "g_cls" + 144 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 145 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 145 &&? G "g_cls" + 145 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 146 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 146 &&? G "g_cls" + 146 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 147 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 147 &&? G "g_cls" + 147 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 148 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 148 &&? G "g_cls" + 148 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 149 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 149 &&? G "g_cls" + 149 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 150 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 150 &&? G "g_cls" + 150 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 151 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 151 &&? G "g_cls" + 151 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 152 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 152 &&? G "g_cls" + 152 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 153 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 153 &&? G "g_cls" + 153 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 154 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 154 &&? G "g_cls" + 154 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 155 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 155 &&? G "g_cls" + 155 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 156 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 156 &&? G "g_cls" + 156 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 157 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 157 &&? G "g_cls" + 157 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 158 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 158 &&? G "g_cls" + 158 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 159 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 159 &&? G "g_cls" + 159 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 160 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 160 &&? G "g_cls" + 160 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 161 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 161 &&? G "g_cls" + 161 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 162 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 162 &&? G "g_cls" + 162 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 163 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 163 &&? G "g_cls" + 163 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 164 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 164 &&? G "g_cls" + 164 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 165 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 165 &&? G "g_cls" + 165 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 166 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 166 &&? G "g_cls" + 166 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 167 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 167 &&? G "g_cls" + 167 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 168 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 168 &&? G "g_cls" + 168 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 169 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 169 &&? G "g_cls" + 169 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 170 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 170 &&? G "g_cls" + 170 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 171 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 171 &&? G "g_cls" + 171 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 172 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 172 &&? G "g_cls" + 172 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 173 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 173 &&? G "g_cls" + 173 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 174 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 174 &&? G "g_cls" + 174 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 175 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 175 &&? G "g_cls" + 175 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 176 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 176 &&? G "g_cls" + 176 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 177 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 177 &&? G "g_cls" + 177 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 178 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 178 &&? G "g_cls" + 178 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 179 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 179 &&? G "g_cls" + 179 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 180 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 180 &&? G "g_cls" + 180 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 181 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 181 &&? G "g_cls" + 181 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 182 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 182 &&? G "g_cls" + 182 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 183 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 183 &&? G "g_cls" + 183 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 184 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 184 &&? G "g_cls" + 184 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 185 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 185 &&? G "g_cls" + 185 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 186 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 186 &&? G "g_cls" + 186 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 187 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 187 &&? G "g_cls" + 187 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 188 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 188 &&? G "g_cls" + 188 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 189 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 189 &&? G "g_cls" + 189 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 190 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 190 &&? G "g_cls" + 190 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 191 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 191 &&? G "g_cls" + 191 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 192 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 192 &&? G "g_cls" + 192 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 193 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 193 &&? G "g_cls" + 193 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 194 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 194 &&? G "g_cls" + 194 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 195 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 195 &&? G "g_cls" + 195 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 196 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 196 &&? G "g_cls" + 196 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 197 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 197 &&? G "g_cls" + 197 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 198 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 198 &&? G "g_cls" + 198 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 199 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 199 &&? G "g_cls" + 199 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 200 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 200 &&? G "g_cls" + 200 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 201 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 201 &&? G "g_cls" + 201 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 202 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 202 &&? G "g_cls" + 202 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 203 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 203 &&? G "g_cls" + 203 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 204 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 204 &&? G "g_cls" + 204 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 205 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 205 &&? G "g_cls" + 205 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 206 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 206 &&? G "g_cls" + 206 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 207 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 207 &&? G "g_cls" + 207 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 208 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 208 &&? G "g_cls" + 208 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 209 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 209 &&? G "g_cls" + 209 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 210 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 210 &&? G "g_cls" + 210 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 211 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 211 &&? G "g_cls" + 211 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 212 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 212 &&? G "g_cls" + 212 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 213 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 213 &&? G "g_cls" + 213 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 214 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 214 &&? G "g_cls" + 214 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 215 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 215 &&? G "g_cls" + 215 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 216 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 216 &&? G "g_cls" + 216 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 217 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 217 &&? G "g_cls" + 217 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 218 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 218 &&? G "g_cls" + 218 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 219 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 219 &&? G "g_cls" + 219 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 220 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 220 &&? G "g_cls" + 220 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 221 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 221 &&? G "g_cls" + 221 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 222 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 222 &&? G "g_cls" + 222 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 223 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 223 &&? G "g_cls" + 223 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 224 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 224 &&? G "g_cls" + 224 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 225 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 225 &&? G "g_cls" + 225 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 226 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 226 &&? G "g_cls" + 226 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 227 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 227 &&? G "g_cls" + 227 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 228 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 228 &&? G "g_cls" + 228 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 229 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 229 &&? G "g_cls" + 229 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 230 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 230 &&? G "g_cls" + 230 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 231 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 231 &&? G "g_cls" + 231 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 232 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 232 &&? G "g_cls" + 232 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 233 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 233 &&? G "g_cls" + 233 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 234 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 234 &&? G "g_cls" + 234 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 235 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 235 &&? G "g_cls" + 235 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 236 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 236 &&? G "g_cls" + 236 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 237 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 237 &&? G "g_cls" + 237 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 238 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 238 &&? G "g_cls" + 238 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 239 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 239 &&? G "g_cls" + 239 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 240 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 240 &&? G "g_cls" + 240 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 241 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 241 &&? G "g_cls" + 241 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 242 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 242 &&? G "g_cls" + 242 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 243 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 243 &&? G "g_cls" + 243 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 244 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 244 &&? G "g_cls" + 244 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 245 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 245 &&? G "g_cls" + 245 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 246 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 246 &&? G "g_cls" + 246 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 247 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 247 &&? G "g_cls" + 247 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 248 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 248 &&? G "g_cls" + 248 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 249 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 249 &&? G "g_cls" + 249 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 250 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 250 &&? G "g_cls" + 250 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 251 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 251 &&? G "g_cls" + 251 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 252 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 252 &&? G "g_cls" + 252 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 253 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 253 &&? G "g_cls" + 253 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 254 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 254 &&? G "g_cls" + 254 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_cls" + 255 ;;
     ASSERT (G "g_cls$b" <=? G "g_cls" + 255 &&? G "g_cls" + 255 + 1 <=? G "g_cls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [256] ;;
    (G "g_dcls" ::= G "ret_galloc" + 0 ;;
     G "g_dcls$b" ::= G "ret_galloc$b" ;;
     G "g_dcls$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_dcls" + 43 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 43 &&? G "g_dcls" + 43 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_dcls" + 45 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 45 &&? G "g_dcls" + 45 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 16 ;;
     "$a" ::= G "g_dcls" + 46 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 46 &&? G "g_dcls" + 46 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_dcls" + 48 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 48 &&? G "g_dcls" + 48 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_dcls" + 49 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 49 &&? G "g_dcls" + 49 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_dcls" + 50 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 50 &&? G "g_dcls" + 50 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_dcls" + 51 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 51 &&? G "g_dcls" + 51 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_dcls" + 52 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 52 &&? G "g_dcls" + 52 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_dcls" + 53 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 53 &&? G "g_dcls" + 53 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_dcls" + 54 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 54 &&? G "g_dcls" + 54 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_dcls" + 55 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 55 &&? G "g_dcls" + 55 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_dcls" + 56 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 56 &&? G "g_dcls" + 56 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_dcls" + 57 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 57 &&? G "g_dcls" + 57 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 32 ;;
     "$a" ::= G "g_dcls" + 69 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 69 &&? G "g_dcls" + 69 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 32 ;;
     "$a" ::= G "g_dcls" + 101 ;;
     ASSERT (G "g_dcls$b" <=? G "g_dcls" + 101 &&? G "g_dcls" + 101 + 1 <=? G "g_dcls$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [20] ;;
    (G "g_msgs" ::= G "ret_galloc" + 0 ;;
     G "g_msgs$b" ::= G "ret_galloc$b" ;;
     G "g_msgs$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_msgs" + 1 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 1 &&? G "g_msgs" + 1 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_msgs" + 2 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 2 &&? G "g_msgs" + 2 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_msgs" + 3 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 3 &&? G "g_msgs" + 3 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_msgs" + 4 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 4 &&? G "g_msgs" + 4 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_msgs" + 5 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 5 &&? G "g_msgs" + 5 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_msgs" + 6 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 6 &&? G "g_msgs" + 6 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 7 ;;
     "$a" ::= G "g_msgs" + 7 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 7 &&? G "g_msgs" + 7 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_msgs" + 8 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 8 &&? G "g_msgs" + 8 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 9 ;;
     "$a" ::= G "g_msgs" + 9 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 9 &&? G "g_msgs" + 9 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_msgs" + 10 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 10 &&? G "g_msgs" + 10 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 11 ;;
     "$a" ::= G "g_msgs" + 11 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 11 &&? G "g_msgs" + 11 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_msgs" + 12 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 12 &&? G "g_msgs" + 12 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 13 ;;
     "$a" ::= G "g_msgs" + 13 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 13 &&? G "g_msgs" + 13 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 14 ;;
     "$a" ::= G "g_msgs" + 14 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 14 &&? G "g_msgs" + 14 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 15 ;;
     "$a" ::= G "g_msgs" + 15 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 15 &&? G "g_msgs" + 15 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 16 ;;
     "$a" ::= G "g_msgs" + 16 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 16 &&? G "g_msgs" + 16 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 17 ;;
     "$a" ::= G "g_msgs" + 17 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 17 &&? G "g_msgs" + 17 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 18 ;;
     "$a" ::= G "g_msgs" + 18 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 18 &&? G "g_msgs" + 18 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 19 ;;
     "$a" ::= G "g_msgs" + 19 ;;
     ASSERT (G "g_msgs$b" <=? G "g_msgs" + 19 &&? G "g_msgs" + 19 + 1 <=? G "g_msgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   G "h_kind" ::= 0 ;;
   WHEN (G "$n" >=? 1) (
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
     (CALL "cls_has" [G "h_c", 2] ;;
      G "h_y" ::= G "ret_cls_has") ;;
     WHEN (G "h_y" !=? 0) (
       CALL "pad_copy" [G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
       (G "h_hdr" ::= G "ret_pad_copy" + 0 ;;
        G "h_hdr$b" ::= G "ret_pad_copy$b" ;;
        G "h_hdr$e" ::= G "ret_pad_copy$e") ;;
       CALL "alloca" [8] ;;
       (G "h_endp" ::= G "ret_alloca" + 0 ;;
        G "h_endp$b" ::= G "ret_alloca$b" ;;
        G "h_endp$e" ::= G "ret_alloca$e") ;;
       CALL "alloca" [8] ;;
       (G "h_msgp" ::= G "ret_alloca" + 0 ;;
        G "h_msgp$b" ::= G "ret_alloca$b" ;;
        G "h_msgp$e" ::= G "ret_alloca$e") ;;
       (G "h_m" ::= 0 ;;
        G "h_m$b" ::= 0 ;;
        G "h_m$e" ::= 0) ;;
       ("$v" ::= G "h_m" ;;
        "$a" ::= G "h_msgp" + 0 ;;
        ASSERT (G "h_msgp$b" <=? G "h_msgp" + 0 &&? G "h_msgp" + 0 + 8 <=? G "h_msgp$e") ;;
        "mbase"⟦V "$a"⟧ ::= G "h_m$b" ;;
        "mend"⟦V "$a"⟧ ::= G "h_m$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP) ;;
       CALL "malloc" [16] ;;
       (G "h_val" ::= G "ret_malloc" + 0 ;;
        G "h_val$b" ::= G "ret_malloc$b" ;;
        G "h_val$e" ::= G "ret_malloc$e") ;;
       CALL "scan_num" [G "h_hdr" + 0, G "h_hdr$b", G "h_hdr$e", G "h_endp" + 0, G "h_endp$b", G "h_endp$e", 16, G "h_val" + 0, G "h_val$b", G "h_val$e", G "h_msgp" + 0, G "h_msgp$b", G "h_msgp$e"] ;;
       IF (G "ret_scan_num" !=? 0) (
         G "h_kind" ::= 1 ;;
         ("$a" ::= G "h_val" + 0 ;;
          ASSERT (G "h_val$b" <=? G "h_val" + 0 &&? G "h_val" + 0 + 8 <=? G "h_val$e") ;;
          G "h_tag" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         G "h_tag" ::= BV.cast 8 (G "h_tag") ;;
         ("$a" ::= G "h_endp" + 0 ;;
          ASSERT (G "h_endp$b" <=? G "h_endp" + 0 &&? G "h_endp" + 0 + 8 <=? G "h_endp$e") ;;
          G "h_end" ::= A "mem" (V "$a") ;;
          G "h_end$b" ::= A "mbase" (V "$a") ;;
          G "h_end$e" ::= A "mend" (V "$a")) ;;
         WHEN (G "h_tag" !=? 20) (
           "$a" ::= G "h_val" + 8 ;;
           ASSERT (G "h_val$b" <=? G "h_val" + 8 &&? G "h_val" + 8 + 8 <=? G "h_val$e") ;;
           G "h_u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0))))))))) (
         G "h_kind" ::= 2 ;;
         ("$a" ::= G "h_msgp" + 0 ;;
          ASSERT (G "h_msgp$b" <=? G "h_msgp" + 0 &&? G "h_msgp" + 0 + 8 <=? G "h_msgp$e") ;;
          G "h_m" ::= A "mem" (V "$a") ;;
          G "h_m$b" ::= A "mbase" (V "$a") ;;
          G "h_m$e" ::= A "mend" (V "$a")) ;;
         IF (G "h_m" ==? 0) (
           G "h_msg" ::= 0) (
           "$a" ::= G "h_m" + 0 ;;
           ASSERT (G "h_m$b" <=? G "h_m" + 0 &&? G "h_m" + 0 + 1 <=? G "h_m$e") ;;
           G "h_msg" ::= A "mem" (V "$a") + 256 * 0) ;;
         "$a" ::= G "h_endp" + 0 ;;
         ASSERT (G "h_endp$b" <=? G "h_endp" + 0 &&? G "h_endp" + 0 + 8 <=? G "h_endp$e") ;;
         G "h_end" ::= A "mem" (V "$a") ;;
         G "h_end$b" ::= A "mbase" (V "$a") ;;
         G "h_end$e" ::= A "mend" (V "$a"))))) ;;
  G "stk_top" ::= V "$sp"

def cls_hasBody : Cmd :=
  ("$a" ::= G "g_cls" + V "c" ;;
   ASSERT (G "g_cls$b" <=? G "g_cls" + V "c" &&? G "g_cls" + V "c" + 1 <=? G "g_cls$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (BV.band 8 (V "x") (V "m") !=? 0) (
    G "ret_cls_has" ::= 1 ;;
    RET) (
    G "ret_cls_has" ::= 0 ;;
    RET)

def dcls_hasBody : Cmd :=
  ("$a" ::= G "g_dcls" + V "d" ;;
   ASSERT (G "g_dcls$b" <=? G "g_dcls" + V "d" &&? G "g_dcls" + V "d" + 1 <=? G "g_dcls$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (BV.band 8 (V "x") (V "m") !=? 0) (
    G "ret_dcls_has" ::= 1 ;;
    RET) (
    G "ret_dcls_has" ::= 0 ;;
    RET)

def word_infBody : Cmd :=
  ((("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" ==? 73) (
      "ok" ::= 1) (
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 105) ("ok" ::= 1) ("ok" ::= 0))) ;;
   WHEN (V "ok" ==? 1) (
     (("$a" ::= V "cur" + 1 ;;
       ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 78) (
        "ok" ::= 1) (
        ("$a" ::= V "cur" + 1 ;;
         ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "c" ==? 110) ("ok" ::= 1) ("ok" ::= 0))) ;;
     WHEN (V "ok" ==? 1) (
       ("$a" ::= V "cur" + 2 ;;
        ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "c" ==? 70) (
         "ok" ::= 1) (
         ("$a" ::= V "cur" + 2 ;;
          ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "c" ==? 102) ("ok" ::= 1) ("ok" ::= 0))))) ;;
  WHEN (V "ok" ==? 1) (
    ((("$a" ::= V "cur" + 3 ;;
       ASSERT (V "cur$b" <=? V "cur" + 3 &&? V "cur" + 3 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 73) (
        "ok" ::= 1) (
        ("$a" ::= V "cur" + 3 ;;
         ASSERT (V "cur$b" <=? V "cur" + 3 &&? V "cur" + 3 + 1 <=? V "cur$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "c" ==? 105) ("ok" ::= 1) ("ok" ::= 0))) ;;
     WHEN (V "ok" ==? 1) (
       (("$a" ::= V "cur" + 4 ;;
         ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 1 <=? V "cur$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "c" ==? 78) (
          "ok" ::= 1) (
          ("$a" ::= V "cur" + 4 ;;
           ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 1 <=? V "cur$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "c" ==? 110) ("ok" ::= 1) ("ok" ::= 0))) ;;
       WHEN (V "ok" ==? 1) (
         (("$a" ::= V "cur" + 5 ;;
           ASSERT (V "cur$b" <=? V "cur" + 5 &&? V "cur" + 5 + 1 <=? V "cur$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "c" ==? 73) (
            "ok" ::= 1) (
            ("$a" ::= V "cur" + 5 ;;
             ASSERT (V "cur$b" <=? V "cur" + 5 &&? V "cur" + 5 + 1 <=? V "cur$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            IF (V "c" ==? 105) ("ok" ::= 1) ("ok" ::= 0))) ;;
         WHEN (V "ok" ==? 1) (
           (("$a" ::= V "cur" + 6 ;;
             ASSERT (V "cur$b" <=? V "cur" + 6 &&? V "cur" + 6 + 1 <=? V "cur$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            IF (V "c" ==? 84) (
              "ok" ::= 1) (
              ("$a" ::= V "cur" + 6 ;;
               ASSERT (V "cur$b" <=? V "cur" + 6 &&? V "cur" + 6 + 1 <=? V "cur$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              IF (V "c" ==? 116) ("ok" ::= 1) ("ok" ::= 0))) ;;
           WHEN (V "ok" ==? 1) (
             ("$a" ::= V "cur" + 7 ;;
              ASSERT (V "cur$b" <=? V "cur" + 7 &&? V "cur" + 7 + 1 <=? V "cur$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             IF (V "c" ==? 89) (
               "ok" ::= 1) (
               ("$a" ::= V "cur" + 7 ;;
                ASSERT (V "cur$b" <=? V "cur" + 7 &&? V "cur" + 7 + 1 <=? V "cur$e") ;;
                "c" ::= A "mem" (V "$a") + 256 * 0) ;;
               IF (V "c" ==? 121) ("ok" ::= 1) ("ok" ::= 0))))))) ;;
    IF (V "ok" ==? 1) (
      "t" ::= V "cur" + 8 ;;
      "t$b" ::= V "cur$b" ;;
      "t$e" ::= V "cur$e") (
      "t" ::= V "cur" + 3 ;;
      "t$b" ::= V "cur$b" ;;
      "t$e" ::= V "cur$e") ;;
    ("$v" ::= V "t" ;;
     "$a" ::= V "endp" + 0 ;;
     ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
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
    ("$v" ::= 20 ;;
     "$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= BV.bor 64 9218868437227405312 (BV.shl 64 (V "sign") 63) ;;
     "$a" ::= V "val" + 8 ;;
     ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    G "ret_word_inf" ::= 1 ;;
    RET) ;;
  G "ret_word_inf" ::= 0 ;;
  RET

def word_nanBody : Cmd :=
  ((("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" ==? 78) (
      "ok" ::= 1) (
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 110) ("ok" ::= 1) ("ok" ::= 0))) ;;
   WHEN (V "ok" ==? 1) (
     (("$a" ::= V "cur" + 1 ;;
       ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 65) (
        "ok" ::= 1) (
        ("$a" ::= V "cur" + 1 ;;
         ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "c" ==? 97) ("ok" ::= 1) ("ok" ::= 0))) ;;
     WHEN (V "ok" ==? 1) (
       ("$a" ::= V "cur" + 2 ;;
        ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "c" ==? 78) (
         "ok" ::= 1) (
         ("$a" ::= V "cur" + 2 ;;
          ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "c" ==? 110) ("ok" ::= 1) ("ok" ::= 0))))) ;;
  WHEN (V "ok" ==? 1) (
    ("t" ::= V "cur" + 3 ;;
     "t$b" ::= V "cur$b" ;;
     "t$e" ::= V "cur$e") ;;
    ("$v" ::= V "t" ;;
     "$a" ::= V "endp" + 0 ;;
     ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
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
    ("$v" ::= 20 ;;
     "$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= BV.bor 64 9221120237041090560 (BV.shl 64 (V "sign") 63) ;;
     "$a" ::= V "val" + 8 ;;
     ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    G "ret_word_nan" ::= 1 ;;
    RET) ;;
  G "ret_word_nan" ::= 0 ;;
  RET

def word_specialBody : Cmd :=
  CALL "word_inf" [V "sign", V "cur" + 0, V "cur$b", V "cur$e", V "endp" + 0, V "endp$b", V "endp$e", V "val" + 0, V "val$b", V "val$e"] ;;
  WHEN (G "ret_word_inf" !=? 0) (
    G "ret_word_special" ::= 1 ;;
    RET) ;;
  CALL "word_nan" [V "sign", V "cur" + 0, V "cur$b", V "cur$e", V "endp" + 0, V "endp$b", V "endp$e", V "val" + 0, V "val$b", V "val$e"] ;;
  WHEN (G "ret_word_nan" !=? 0) (
    G "ret_word_special" ::= 1 ;;
    RET) ;;
  G "ret_word_special" ::= 0 ;;
  RET

def to_realBody : Cmd :=
  "i" ::= 0 ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "c" ==? 45 ||? V "c" ==? 43) ("i" ::= 1) ;;
  ("$a" ::= V "s" + V "i" ;;
   ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "c" >=? 48 &&? V "c" <=? 57) (
    "i" ::= V "i" + 1 ;;
    "$a" ::= V "s" + V "i" ;;
    ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "c" ==? 46) (
    "i" ::= V "i" + 1 ;;
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHILE (V "c" >=? 48 &&? V "c" <=? 57) (
      "i" ::= V "i" + 1 ;;
      "$a" ::= V "s" + V "i" ;;
      ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0)) ;;
  WHEN (V "c" ==? 101 ||? V "c" ==? 69) (
    "j" ::= V "i" + 1 ;;
    ("$a" ::= V "s" + V "j" ;;
     ASSERT (V "s$b" <=? V "s" + V "j" &&? V "s" + V "j" + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" ==? 45 ||? V "c" ==? 43) (
      "j" ::= V "j" + 1 ;;
      "$a" ::= V "s" + V "j" ;;
      ASSERT (V "s$b" <=? V "s" + V "j" &&? V "s" + V "j" + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" >=? 48 &&? V "c" <=? 57) (
      "i" ::= V "j" ;;
      WHILE (V "c" >=? 48 &&? V "c" <=? 57) (
        "i" ::= V "i" + 1 ;;
        "$a" ::= V "s" + V "i" ;;
        ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0))) ;;
  ("t" ::= V "s" + V "i" ;;
   "t$b" ::= V "s$b" ;;
   "t$e" ::= V "s$e") ;;
  "$v" ::= V "t" ;;
  "$a" ::= V "ep" + 0 ;;
  ASSERT (V "ep$b" <=? V "ep" + 0 &&? V "ep" + 0 + 8 <=? V "ep$e") ;;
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
  SKIP

def scan_numBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("hdr" ::= V "cur" + 0 ;;
    "hdr$b" ::= V "cur$b" ;;
    "hdr$e" ::= V "cur$e") ;;
   ("dot" ::= 0 ;;
    "dot$b" ::= 0 ;;
    "dot$e" ::= 0) ;;
   CALL "alloca" [8] ;;
   ("fp" ::= G "ret_alloca" + 0 ;;
    "fp$b" ::= G "ret_alloca$b" ;;
    "fp$e" ::= G "ret_alloca$e") ;;
   ("t" ::= 0 ;;
    "t$b" ::= 0 ;;
    "t$e" ::= 0) ;;
   ("$v" ::= V "t" ;;
    "$a" ::= V "fp" + 0 ;;
    ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 8 <=? V "fp$e") ;;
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
   ("$a" ::= V "hdr" + 0 ;;
    ASSERT (V "hdr$b" <=? V "hdr" + 0 &&? V "hdr" + 0 + 1 <=? V "hdr$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "c" ==? 45) ("sign" ::= 1) ("sign" ::= 0) ;;
   ("cur" ::= V "cur" + V "sign" ;;
    "cur$b" ::= V "cur$b" ;;
    "cur$e" ::= V "cur$e") ;;
   ("$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   "sig" ::= BV.cast 8 (V "c" - 48) ;;
   ("$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   (CALL "dcls_has" [V "c", 3] ;;
    "x" ::= G "ret_dcls_has") ;;
   WHEN (V "x" ==? 0) (
     WHEN (BV.band 32 (V "flg") 16 !=? 0) (
       CALL "word_special" [V "sign", V "cur" + 0, V "cur$b", V "cur$e", V "endp" + 0, V "endp$b", V "endp$e", V "val" + 0, V "val$b", V "val$e"] ;;
       WHEN (G "ret_word_special" !=? 0) (
         G "ret_scan_num" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("t" ::= V "cur" + -1 ;;
      "t$b" ::= V "cur$b" ;;
      "t$e" ::= V "cur$e") ;;
     (("mp" ::= G "g_msgs" + 8 ;;
       "mp$b" ::= G "g_msgs$b" ;;
       "mp$e" ::= G "g_msgs$e") ;;
      "$v" ::= V "mp" ;;
      "$a" ::= V "msgp" + 0 ;;
      ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
      "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     ("$v" ::= V "t" ;;
      "$a" ::= V "endp" + 0 ;;
      ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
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
     G "ret_scan_num" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "c" ==? 48) (
     ("cur" ::= V "cur" + 1 ;;
      "cur$b" ::= V "cur$b" ;;
      "cur$e" ::= V "cur$e") ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     (CALL "dcls_has" [V "c", 3] ;;
      "x" ::= G "ret_dcls_has") ;;
     WHEN (V "x" !=? 0) (
       ("t" ::= V "cur" + -1 ;;
        "t$b" ::= V "cur$b" ;;
        "t$e" ::= V "cur$e") ;;
       (("mp" ::= G "g_msgs" + 9 ;;
         "mp$b" ::= G "g_msgs$b" ;;
         "mp$e" ::= G "g_msgs$e") ;;
        "$v" ::= V "mp" ;;
        "$a" ::= V "msgp" + 0 ;;
        ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
        "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
        "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP) ;;
       ("$v" ::= V "t" ;;
        "$a" ::= V "endp" + 0 ;;
        ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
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
       G "ret_scan_num" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     (CALL "dcls_has" [V "c", 48] ;;
      "x" ::= G "ret_dcls_has") ;;
     WHEN (V "x" ==? 0) (
       ("$v" ::= BV.bor 64 4 (BV.shl 64 (V "sign") 3) ;;
        "$a" ::= V "val" + 0 ;;
        ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
       IF (V "sign" !=? 0) (
         "$v" ::= BV.neg 64 0 ;;
         "$a" ::= V "val" + 8 ;;
         ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) (
         "$v" ::= 0 ;;
         "$a" ::= V "val" + 8 ;;
         ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
       ("$v" ::= V "cur" ;;
        "$a" ::= V "endp" + 0 ;;
        ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
        "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
        "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP) ;;
       G "ret_scan_num" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     (CALL "dcls_has" [V "c", 3] ;;
      "x" ::= G "ret_dcls_has") ;;
     WHILE (V "x" !=? 0) (
       ("cur" ::= V "cur" + 1 ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       CALL "dcls_has" [V "c", 3] ;;
       "x" ::= G "ret_dcls_has") ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" ==? 46) (
       ("dot" ::= V "cur" + 0 ;;
        "dot$b" ::= V "cur$b" ;;
        "dot$e" ::= V "cur$e") ;;
       ("cur" ::= V "cur" + 1 ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("cur" ::= V "cur" + 1 ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       (CALL "dcls_has" [V "c", 3] ;;
        "x" ::= G "ret_dcls_has") ;;
       WHEN (V "x" ==? 0) (
         ("t" ::= V "cur" + -1 ;;
          "t$b" ::= V "cur$b" ;;
          "t$e" ::= V "cur$e") ;;
         (("mp" ::= G "g_msgs" + 10 ;;
           "mp$b" ::= G "g_msgs$b" ;;
           "mp$e" ::= G "g_msgs$e") ;;
          "$v" ::= V "mp" ;;
          "$a" ::= V "msgp" + 0 ;;
          ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         ("$v" ::= V "t" ;;
          "$a" ::= V "endp" + 0 ;;
          ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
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
         G "ret_scan_num" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       (CALL "dcls_has" [V "c", 3] ;;
        "x" ::= G "ret_dcls_has") ;;
       WHILE (V "x" !=? 0) (
         ("cur" ::= V "cur" + 1 ;;
          "cur$b" ::= V "cur$b" ;;
          "cur$e" ::= V "cur$e") ;;
         ("$a" ::= V "cur" + 0 ;;
          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         CALL "dcls_has" [V "c", 3] ;;
         "x" ::= G "ret_dcls_has")) ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     (CALL "dcls_has" [V "c", 32] ;;
      "x" ::= G "ret_dcls_has") ;;
     WHEN (V "x" !=? 0) (
       ("$a" ::= V "cur" + 1 ;;
        ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       (CALL "dcls_has" [V "c", 12] ;;
        "x" ::= G "ret_dcls_has") ;;
       ("cur" ::= V "cur" + (1 + V "x") ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("cur" ::= V "cur" + 1 ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       (CALL "dcls_has" [V "c", 3] ;;
        "x" ::= G "ret_dcls_has") ;;
       WHEN (V "x" ==? 0) (
         ("t" ::= V "cur" + -1 ;;
          "t$b" ::= V "cur$b" ;;
          "t$e" ::= V "cur$e") ;;
         (("mp" ::= G "g_msgs" + 11 ;;
           "mp$b" ::= G "g_msgs$b" ;;
           "mp$e" ::= G "g_msgs$e") ;;
          "$v" ::= V "mp" ;;
          "$a" ::= V "msgp" + 0 ;;
          ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         ("$v" ::= V "t" ;;
          "$a" ::= V "endp" + 0 ;;
          ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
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
         G "ret_scan_num" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       (CALL "dcls_has" [V "c", 3] ;;
        "x" ::= G "ret_dcls_has") ;;
       WHILE (V "x" !=? 0) (
         ("cur" ::= V "cur" + 1 ;;
          "cur$b" ::= V "cur$b" ;;
          "cur$e" ::= V "cur$e") ;;
         ("$a" ::= V "cur" + 0 ;;
          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         CALL "dcls_has" [V "c", 3] ;;
         "x" ::= G "ret_dcls_has")) ;;
     CALL "to_real" [V "hdr" + 0, V "hdr$b", V "hdr$e", V "fp" + 0, V "fp$b", V "fp$e"] ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "val" + 8 ;;
      ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     ("$a" ::= V "fp" + 0 ;;
      ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 8 <=? V "fp$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "t" !=? V "cur") (
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "c" ==? 44) ("cut" ::= 1) ("cut" ::= 0) ;;
       WHEN (V "dot" !=? 0) (
         "$v" ::= 44 ;;
         "$a" ::= V "dot" + 0 ;;
         ASSERT (V "dot$b" <=? V "dot" + 0 &&? V "dot" + 0 + 1 <=? V "dot$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       WHEN (V "cut" ==? 1) (
         "$v" ::= 32 ;;
         "$a" ::= V "cur" + 0 ;;
         ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       CALL "to_real" [V "hdr" + 0, V "hdr$b", V "hdr$e", V "fp" + 0, V "fp$b", V "fp$e"] ;;
       ("$v" ::= 0 ;;
        "$a" ::= V "val" + 8 ;;
        ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
       WHEN (V "cut" ==? 1) (
         "$v" ::= 44 ;;
         "$a" ::= V "cur" + 0 ;;
         ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       ("$a" ::= V "fp" + 0 ;;
        ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 8 <=? V "fp$e") ;;
        "t" ::= A "mem" (V "$a") ;;
        "t$b" ::= A "mbase" (V "$a") ;;
        "t$e" ::= A "mend" (V "$a")) ;;
       WHEN (V "t" !=? V "cur") (
         (("mp" ::= G "g_msgs" + 12 ;;
           "mp$b" ::= G "g_msgs$b" ;;
           "mp$e" ::= G "g_msgs$e") ;;
          "$v" ::= V "mp" ;;
          "$a" ::= V "msgp" + 0 ;;
          ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         ("$v" ::= V "hdr" ;;
          "$a" ::= V "endp" + 0 ;;
          ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "hdr$b" ;;
          "mend"⟦V "$a"⟧ ::= V "hdr$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         G "ret_scan_num" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$a" ::= V "val" + 8 ;;
      ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     IF (V "x" ==? 9218868437227405312) (
       "y" ::= 1) (
       ("$a" ::= V "val" + 8 ;;
        ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       IF (V "x" ==? 18442240474082181120) ("y" ::= 1) ("y" ::= 0)) ;;
     WHEN (V "y" ==? 1) (
       WHEN (BV.band 32 (V "flg") 16 ==? 0) (
         (("mp" ::= G "g_msgs" + 13 ;;
           "mp$b" ::= G "g_msgs$b" ;;
           "mp$e" ::= G "g_msgs$e") ;;
          "$v" ::= V "mp" ;;
          "$a" ::= V "msgp" + 0 ;;
          ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         ("$v" ::= V "hdr" ;;
          "$a" ::= V "endp" + 0 ;;
          ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "hdr$b" ;;
          "mend"⟦V "$a"⟧ ::= V "hdr$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         G "ret_scan_num" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$v" ::= 20 ;;
      "$a" ::= V "val" + 0 ;;
      ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     ("$v" ::= V "cur" ;;
      "$a" ::= V "endp" + 0 ;;
      ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
      "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     G "ret_scan_num" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     "i" ::= 1 ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1 &&? V "i" <=? 18) (
       ("$a" ::= V "cur" + V "i" ;;
        ASSERT (V "cur$b" <=? V "cur" + V "i" &&? V "cur" + V "i" + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "num" ::= BV.cast 64 (V "c" - 48) ;;
       IF (V "num" <=? 9) (
         "sig" ::= BV.add 64 (V "num") (BV.mul 64 (V "sig") 10) ;;
         "i" ::= V "i" + 1) (
         "go" ::= 0)) ;;
     IF (V "go" ==? 0) (
       "cur" ::= V "cur" + V "i" ;;
       "cur$b" ::= V "cur$b" ;;
       "cur$e" ::= V "cur$e") (
       ("cur" ::= V "cur" + 19 ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       (CALL "dcls_has" [V "c", 3] ;;
        "x" ::= G "ret_dcls_has") ;;
       WHEN (V "x" !=? 0) (
         ("$a" ::= V "cur" + 1 ;;
          ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         (CALL "dcls_has" [V "c", 51] ;;
          "x" ::= G "ret_dcls_has") ;;
         WHEN (V "x" ==? 0) (
           ("$a" ::= V "cur" + 0 ;;
            ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           "num" ::= BV.cast 8 (V "c" - 48) ;;
           WHEN (V "sig" <? 1844674407370955161 ||? V "sig" ==? 1844674407370955161 &&? V "num" <=? 5) (
             "sig" ::= BV.add 64 (V "num") (BV.mul 64 (V "sig") 10) ;;
             ("cur" ::= V "cur" + 1 ;;
              "cur$b" ::= V "cur$b" ;;
              "cur$e" ::= V "cur$e") ;;
             WHEN (V "sign" !=? 0) (
               ("$v" ::= 20 ;;
                "$a" ::= V "val" + 0 ;;
                ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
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
                "$a" ::= V "val" + 8 ;;
                ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               ("$v" ::= V "cur" ;;
                "$a" ::= V "endp" + 0 ;;
                ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
                "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
                "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
                "mem"⟦V "$a"⟧ ::= V "$v" ;;
                "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                SKIP) ;;
               G "ret_scan_num" ::= 1 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) ;;
             ("$v" ::= BV.bor 64 4 (BV.shl 64 (V "sign") 3) ;;
              "$a" ::= V "val" + 0 ;;
              ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
             IF (V "sign" !=? 0) (
               "$v" ::= BV.neg 64 (V "sig") ;;
               "$a" ::= V "val" + 8 ;;
               ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) (
               "$v" ::= V "sig" ;;
               "$a" ::= V "val" + 8 ;;
               ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
             ("$v" ::= V "cur" ;;
              "$a" ::= V "endp" + 0 ;;
              ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
              "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
              "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
              "mem"⟦V "$a"⟧ ::= V "$v" ;;
              "mem"⟦V "$a" + 1⟧ ::= 0 ;;
              "mem"⟦V "$a" + 2⟧ ::= 0 ;;
              "mem"⟦V "$a" + 3⟧ ::= 0 ;;
              "mem"⟦V "$a" + 4⟧ ::= 0 ;;
              "mem"⟦V "$a" + 5⟧ ::= 0 ;;
              "mem"⟦V "$a" + 6⟧ ::= 0 ;;
              "mem"⟦V "$a" + 7⟧ ::= 0 ;;
              SKIP) ;;
             G "ret_scan_num" ::= 1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET)))) ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     (CALL "dcls_has" [V "c", 51] ;;
      "x" ::= G "ret_dcls_has") ;;
     WHEN (V "x" ==? 0) (
       WHEN (V "sign" !=? 0 &&? V "sig" >? 9223372036854775808) (
         ("$v" ::= 20 ;;
          "$a" ::= V "val" + 0 ;;
          ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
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
          "$a" ::= V "val" + 8 ;;
          ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
          "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
          "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
          "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
          SKIP) ;;
         ("$v" ::= V "cur" ;;
          "$a" ::= V "endp" + 0 ;;
          ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
          "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         G "ret_scan_num" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$v" ::= BV.bor 64 4 (BV.shl 64 (V "sign") 3) ;;
        "$a" ::= V "val" + 0 ;;
        ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
       IF (V "sign" !=? 0) (
         "$v" ::= BV.neg 64 (V "sig") ;;
         "$a" ::= V "val" + 8 ;;
         ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) (
         "$v" ::= V "sig" ;;
         "$a" ::= V "val" + 8 ;;
         ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
       ("$v" ::= V "cur" ;;
        "$a" ::= V "endp" + 0 ;;
        ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
        "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
        "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP) ;;
       G "ret_scan_num" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     (CALL "dcls_has" [V "c", 3] ;;
      "x" ::= G "ret_dcls_has") ;;
     WHILE (V "x" !=? 0) (
       ("cur" ::= V "cur" + 1 ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       CALL "dcls_has" [V "c", 3] ;;
       "x" ::= G "ret_dcls_has") ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" ==? 46) (
       ("dot" ::= V "cur" + 0 ;;
        "dot$b" ::= V "cur$b" ;;
        "dot$e" ::= V "cur$e") ;;
       ("cur" ::= V "cur" + 1 ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("cur" ::= V "cur" + 1 ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       (CALL "dcls_has" [V "c", 3] ;;
        "x" ::= G "ret_dcls_has") ;;
       WHEN (V "x" ==? 0) (
         ("t" ::= V "cur" + -1 ;;
          "t$b" ::= V "cur$b" ;;
          "t$e" ::= V "cur$e") ;;
         (("mp" ::= G "g_msgs" + 10 ;;
           "mp$b" ::= G "g_msgs$b" ;;
           "mp$e" ::= G "g_msgs$e") ;;
          "$v" ::= V "mp" ;;
          "$a" ::= V "msgp" + 0 ;;
          ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         ("$v" ::= V "t" ;;
          "$a" ::= V "endp" + 0 ;;
          ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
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
         G "ret_scan_num" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       (CALL "dcls_has" [V "c", 3] ;;
        "x" ::= G "ret_dcls_has") ;;
       WHILE (V "x" !=? 0) (
         ("cur" ::= V "cur" + 1 ;;
          "cur$b" ::= V "cur$b" ;;
          "cur$e" ::= V "cur$e") ;;
         ("$a" ::= V "cur" + 0 ;;
          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         CALL "dcls_has" [V "c", 3] ;;
         "x" ::= G "ret_dcls_has")) ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     (CALL "dcls_has" [V "c", 32] ;;
      "x" ::= G "ret_dcls_has") ;;
     WHEN (V "x" !=? 0) (
       ("$a" ::= V "cur" + 1 ;;
        ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       (CALL "dcls_has" [V "c", 12] ;;
        "x" ::= G "ret_dcls_has") ;;
       ("cur" ::= V "cur" + (1 + V "x") ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("cur" ::= V "cur" + 1 ;;
        "cur$b" ::= V "cur$b" ;;
        "cur$e" ::= V "cur$e") ;;
       (CALL "dcls_has" [V "c", 3] ;;
        "x" ::= G "ret_dcls_has") ;;
       WHEN (V "x" ==? 0) (
         ("t" ::= V "cur" + -1 ;;
          "t$b" ::= V "cur$b" ;;
          "t$e" ::= V "cur$e") ;;
         (("mp" ::= G "g_msgs" + 11 ;;
           "mp$b" ::= G "g_msgs$b" ;;
           "mp$e" ::= G "g_msgs$e") ;;
          "$v" ::= V "mp" ;;
          "$a" ::= V "msgp" + 0 ;;
          ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         ("$v" ::= V "t" ;;
          "$a" ::= V "endp" + 0 ;;
          ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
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
         G "ret_scan_num" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       (CALL "dcls_has" [V "c", 3] ;;
        "x" ::= G "ret_dcls_has") ;;
       WHILE (V "x" !=? 0) (
         ("cur" ::= V "cur" + 1 ;;
          "cur$b" ::= V "cur$b" ;;
          "cur$e" ::= V "cur$e") ;;
         ("$a" ::= V "cur" + 0 ;;
          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         CALL "dcls_has" [V "c", 3] ;;
         "x" ::= G "ret_dcls_has")) ;;
     CALL "to_real" [V "hdr" + 0, V "hdr$b", V "hdr$e", V "fp" + 0, V "fp$b", V "fp$e"] ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "val" + 8 ;;
      ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     ("$a" ::= V "fp" + 0 ;;
      ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 8 <=? V "fp$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "t" !=? V "cur") (
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "c" ==? 44) ("cut" ::= 1) ("cut" ::= 0) ;;
       WHEN (V "dot" !=? 0) (
         "$v" ::= 44 ;;
         "$a" ::= V "dot" + 0 ;;
         ASSERT (V "dot$b" <=? V "dot" + 0 &&? V "dot" + 0 + 1 <=? V "dot$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       WHEN (V "cut" ==? 1) (
         "$v" ::= 32 ;;
         "$a" ::= V "cur" + 0 ;;
         ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       CALL "to_real" [V "hdr" + 0, V "hdr$b", V "hdr$e", V "fp" + 0, V "fp$b", V "fp$e"] ;;
       ("$v" ::= 0 ;;
        "$a" ::= V "val" + 8 ;;
        ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
       WHEN (V "cut" ==? 1) (
         "$v" ::= 44 ;;
         "$a" ::= V "cur" + 0 ;;
         ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       ("$a" ::= V "fp" + 0 ;;
        ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 8 <=? V "fp$e") ;;
        "t" ::= A "mem" (V "$a") ;;
        "t$b" ::= A "mbase" (V "$a") ;;
        "t$e" ::= A "mend" (V "$a")) ;;
       WHEN (V "t" !=? V "cur") (
         (("mp" ::= G "g_msgs" + 12 ;;
           "mp$b" ::= G "g_msgs$b" ;;
           "mp$e" ::= G "g_msgs$e") ;;
          "$v" ::= V "mp" ;;
          "$a" ::= V "msgp" + 0 ;;
          ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         ("$v" ::= V "hdr" ;;
          "$a" ::= V "endp" + 0 ;;
          ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "hdr$b" ;;
          "mend"⟦V "$a"⟧ ::= V "hdr$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         G "ret_scan_num" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$a" ::= V "val" + 8 ;;
      ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     IF (V "x" ==? 9218868437227405312) (
       "y" ::= 1) (
       ("$a" ::= V "val" + 8 ;;
        ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       IF (V "x" ==? 18442240474082181120) ("y" ::= 1) ("y" ::= 0)) ;;
     WHEN (V "y" ==? 1) (
       WHEN (BV.band 32 (V "flg") 16 ==? 0) (
         (("mp" ::= G "g_msgs" + 13 ;;
           "mp$b" ::= G "g_msgs$b" ;;
           "mp$e" ::= G "g_msgs$e") ;;
          "$v" ::= V "mp" ;;
          "$a" ::= V "msgp" + 0 ;;
          ASSERT (V "msgp$b" <=? V "msgp" + 0 &&? V "msgp" + 0 + 8 <=? V "msgp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "mp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "mp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         ("$v" ::= V "hdr" ;;
          "$a" ::= V "endp" + 0 ;;
          ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "hdr$b" ;;
          "mend"⟦V "$a"⟧ ::= V "hdr$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         G "ret_scan_num" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$v" ::= 20 ;;
      "$a" ::= V "val" + 0 ;;
      ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     ("$v" ::= V "cur" ;;
      "$a" ::= V "endp" + 0 ;;
      ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
      "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     G "ret_scan_num" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
  G "stk_top" ::= V "$sp"

def pad_copyBody : Cmd :=
  CALL "malloc" [BV.add 64 (V "n") 4] ;;
  ("h" ::= G "ret_malloc" + 0 ;;
   "h$b" ::= G "ret_malloc$b" ;;
   "h$e" ::= G "ret_malloc$e") ;;
  CALL "memcpy" [V "h" + 0, V "h$b", V "h$e", V "s" + 0, V "s$b", V "s$e", V "n"] ;;
  CALL "memset" [V "h" + V "n", V "h$b", V "h$e", 0, 4] ;;
  (G "ret_pad_copy" ::= V "h" + 0 ;;
   G "ret_pad_copy$b" ::= V "h$b" ;;
   G "ret_pad_copy$e" ::= V "h$e") ;;
  RET

/-- `scan_num` of the library code on the padded copy of the input, with the
keywords `inf`, `infinity` and `nan` accepted (flag 16), when the input
starts with `-` or a digit: the value's tag and stop, and an integer's
payload; or the error message and where the scan stopped. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("g_cls" : GVar), ("g_cls$b" : GVar), ("g_cls$e" : GVar), ("g_dcls" : GVar), ("g_dcls$b" : GVar), ("g_dcls$e" : GVar), ("g_hexv" : GVar), ("g_hexv$b" : GVar), ("g_hexv$e" : GVar), ("g_msgs" : GVar), ("g_msgs$b" : GVar), ("g_msgs$e" : GVar), ("ret_cls_has" : GVar), ("ret_dcls_has" : GVar), ("ret_hex4" : GVar), ("ret_scan_quoted" : GVar), ("ret_lit_true" : GVar), ("ret_lit_false" : GVar), ("ret_lit_null" : GVar), ("ret_word_inf" : GVar), ("ret_word_nan" : GVar), ("ret_word_special" : GVar), ("ret_skip_notes" : GVar), ("ret_scan_num" : GVar), ("ret_parse_scalar" : GVar), ("ret_parse_scalar$b" : GVar), ("ret_parse_scalar$e" : GVar), ("ret_pad_copy" : GVar), ("ret_pad_copy$b" : GVar), ("ret_pad_copy$e" : GVar), ("h_kind" : GVar), ("h_c" : GVar), ("h_y" : GVar), ("h_tag" : GVar), ("h_u" : GVar), ("h_msg" : GVar), ("h_hdr" : GVar), ("h_hdr$b" : GVar), ("h_hdr$e" : GVar), ("h_endp" : GVar), ("h_endp$b" : GVar), ("h_endp$e" : GVar), ("h_msgp" : GVar), ("h_msgp$b" : GVar), ("h_msgp$e" : GVar), ("h_m" : GVar), ("h_m$b" : GVar), ("h_m$e" : GVar), ("h_val" : GVar), ("h_val$b" : GVar), ("h_val$e" : GVar), ("h_end" : GVar), ("h_end$b" : GVar), ("h_end$e" : GVar)]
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
    (("main", proc [] ["$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("cls_has", proc ["c", "m"] ["x", "$a", "$v"] cls_hasBody) : PName × Proc),
    (("dcls_has", proc ["d", "m"] ["x", "$a", "$v"] dcls_hasBody) : PName × Proc),
    (("word_inf", proc ["sign", "cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "val", "val$b", "val$e"] ["t", "t$b", "t$e", "c", "ok", "$a", "$v"] word_infBody) : PName × Proc),
    (("word_nan", proc ["sign", "cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "val", "val$b", "val$e"] ["t", "t$b", "t$e", "c", "ok", "$a", "$v"] word_nanBody) : PName × Proc),
    (("word_special", proc ["sign", "cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "val", "val$b", "val$e"] ["$a", "$v"] word_specialBody) : PName × Proc),
    (("to_real", proc ["s", "s$b", "s$e", "ep", "ep$b", "ep$e"] ["t", "t$b", "t$e", "i", "j", "c", "$a", "$v"] to_realBody) : PName × Proc),
    (("scan_num", proc ["cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "flg", "val", "val$b", "val$e", "msgp", "msgp$b", "msgp$e"] [("hdr" : Var), ("hdr$b" : Var), ("hdr$e" : Var), ("dot" : Var), ("dot$b" : Var), ("dot$e" : Var), ("fp" : Var), ("fp$b" : Var), ("fp$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("mp" : Var), ("mp$b" : Var), ("mp$e" : Var), ("sig" : Var), ("num" : Var), ("sign" : Var), ("c" : Var), ("x" : Var), ("y" : Var), ("i" : Var), ("go" : Var), ("cut" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] scan_numBody) : PName × Proc),
    (("pad_copy", proc ["s", "s$b", "s$e", "n"] ["h", "h$b", "h$e", "$a", "$v"] pad_copyBody) : PName × Proc)]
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

/-- The harness's further assumption on the entry state (the API's
documented precondition, or room for what the harness allocates). -/
def contract : Assn := fun σ =>
  1 + 2 * σ.gv "$n" + 4096 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T247
