/-
  memsafe benchmark `memsafe_430`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T430Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T430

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
  ((CALL "galloc" [256] ;;
    (G "g_esc_d" ::= G "ret_galloc" + 0 ;;
     G "g_esc_d$b" ::= G "ret_galloc$b" ;;
     G "g_esc_d$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 0 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 0 &&? G "g_esc_d" + 0 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 1 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 1 &&? G "g_esc_d" + 1 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 2 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 2 &&? G "g_esc_d" + 2 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 3 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 3 &&? G "g_esc_d" + 3 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 4 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 4 &&? G "g_esc_d" + 4 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 5 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 5 &&? G "g_esc_d" + 5 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 6 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 6 &&? G "g_esc_d" + 6 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 7 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 7 &&? G "g_esc_d" + 7 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_d" + 8 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 8 &&? G "g_esc_d" + 8 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_d" + 9 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 9 &&? G "g_esc_d" + 9 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_d" + 10 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 10 &&? G "g_esc_d" + 10 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 11 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 11 &&? G "g_esc_d" + 11 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_d" + 12 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 12 &&? G "g_esc_d" + 12 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_d" + 13 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 13 &&? G "g_esc_d" + 13 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 14 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 14 &&? G "g_esc_d" + 14 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 15 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 15 &&? G "g_esc_d" + 15 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 16 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 16 &&? G "g_esc_d" + 16 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 17 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 17 &&? G "g_esc_d" + 17 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 18 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 18 &&? G "g_esc_d" + 18 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 19 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 19 &&? G "g_esc_d" + 19 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 20 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 20 &&? G "g_esc_d" + 20 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 21 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 21 &&? G "g_esc_d" + 21 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 22 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 22 &&? G "g_esc_d" + 22 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 23 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 23 &&? G "g_esc_d" + 23 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 24 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 24 &&? G "g_esc_d" + 24 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 25 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 25 &&? G "g_esc_d" + 25 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 26 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 26 &&? G "g_esc_d" + 26 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 27 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 27 &&? G "g_esc_d" + 27 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 28 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 28 &&? G "g_esc_d" + 28 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 29 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 29 &&? G "g_esc_d" + 29 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 30 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 30 &&? G "g_esc_d" + 30 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_d" + 31 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 31 &&? G "g_esc_d" + 31 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_d" + 34 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 34 &&? G "g_esc_d" + 34 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_d" + 92 ;;
     ASSERT (G "g_esc_d$b" <=? G "g_esc_d" + 92 &&? G "g_esc_d" + 92 + 1 <=? G "g_esc_d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [256] ;;
    (G "g_esc_ds" ::= G "ret_galloc" + 0 ;;
     G "g_esc_ds$b" ::= G "ret_galloc$b" ;;
     G "g_esc_ds$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 0 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 0 &&? G "g_esc_ds" + 0 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 1 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 1 &&? G "g_esc_ds" + 1 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 2 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 2 &&? G "g_esc_ds" + 2 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 3 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 3 &&? G "g_esc_ds" + 3 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 4 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 4 &&? G "g_esc_ds" + 4 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 5 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 5 &&? G "g_esc_ds" + 5 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 6 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 6 &&? G "g_esc_ds" + 6 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 7 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 7 &&? G "g_esc_ds" + 7 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_ds" + 8 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 8 &&? G "g_esc_ds" + 8 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_ds" + 9 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 9 &&? G "g_esc_ds" + 9 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_ds" + 10 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 10 &&? G "g_esc_ds" + 10 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 11 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 11 &&? G "g_esc_ds" + 11 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_ds" + 12 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 12 &&? G "g_esc_ds" + 12 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_ds" + 13 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 13 &&? G "g_esc_ds" + 13 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 14 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 14 &&? G "g_esc_ds" + 14 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 15 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 15 &&? G "g_esc_ds" + 15 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 16 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 16 &&? G "g_esc_ds" + 16 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 17 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 17 &&? G "g_esc_ds" + 17 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 18 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 18 &&? G "g_esc_ds" + 18 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 19 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 19 &&? G "g_esc_ds" + 19 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 20 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 20 &&? G "g_esc_ds" + 20 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 21 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 21 &&? G "g_esc_ds" + 21 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 22 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 22 &&? G "g_esc_ds" + 22 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 23 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 23 &&? G "g_esc_ds" + 23 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 24 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 24 &&? G "g_esc_ds" + 24 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 25 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 25 &&? G "g_esc_ds" + 25 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 26 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 26 &&? G "g_esc_ds" + 26 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 27 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 27 &&? G "g_esc_ds" + 27 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 28 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 28 &&? G "g_esc_ds" + 28 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 29 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 29 &&? G "g_esc_ds" + 29 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 30 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 30 &&? G "g_esc_ds" + 30 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_ds" + 31 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 31 &&? G "g_esc_ds" + 31 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_ds" + 34 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 34 &&? G "g_esc_ds" + 34 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_ds" + 47 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 47 &&? G "g_esc_ds" + 47 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_ds" + 92 ;;
     ASSERT (G "g_esc_ds$b" <=? G "g_esc_ds" + 92 &&? G "g_esc_ds" + 92 + 1 <=? G "g_esc_ds$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [256] ;;
    (G "g_esc_u" ::= G "ret_galloc" + 0 ;;
     G "g_esc_u$b" ::= G "ret_galloc$b" ;;
     G "g_esc_u$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 0 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 0 &&? G "g_esc_u" + 0 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 1 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 1 &&? G "g_esc_u" + 1 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 2 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 2 &&? G "g_esc_u" + 2 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 3 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 3 &&? G "g_esc_u" + 3 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 4 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 4 &&? G "g_esc_u" + 4 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 5 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 5 &&? G "g_esc_u" + 5 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 6 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 6 &&? G "g_esc_u" + 6 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 7 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 7 &&? G "g_esc_u" + 7 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_u" + 8 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 8 &&? G "g_esc_u" + 8 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_u" + 9 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 9 &&? G "g_esc_u" + 9 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_u" + 10 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 10 &&? G "g_esc_u" + 10 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 11 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 11 &&? G "g_esc_u" + 11 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_u" + 12 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 12 &&? G "g_esc_u" + 12 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_u" + 13 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 13 &&? G "g_esc_u" + 13 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 14 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 14 &&? G "g_esc_u" + 14 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 15 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 15 &&? G "g_esc_u" + 15 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 16 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 16 &&? G "g_esc_u" + 16 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 17 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 17 &&? G "g_esc_u" + 17 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 18 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 18 &&? G "g_esc_u" + 18 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 19 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 19 &&? G "g_esc_u" + 19 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 20 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 20 &&? G "g_esc_u" + 20 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 21 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 21 &&? G "g_esc_u" + 21 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 22 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 22 &&? G "g_esc_u" + 22 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 23 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 23 &&? G "g_esc_u" + 23 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 24 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 24 &&? G "g_esc_u" + 24 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 25 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 25 &&? G "g_esc_u" + 25 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 26 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 26 &&? G "g_esc_u" + 26 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 27 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 27 &&? G "g_esc_u" + 27 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 28 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 28 &&? G "g_esc_u" + 28 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 29 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 29 &&? G "g_esc_u" + 29 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 30 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 30 &&? G "g_esc_u" + 30 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_u" + 31 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 31 &&? G "g_esc_u" + 31 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_u" + 34 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 34 &&? G "g_esc_u" + 34 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_u" + 92 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 92 &&? G "g_esc_u" + 92 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 192 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 192 &&? G "g_esc_u" + 192 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 193 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 193 &&? G "g_esc_u" + 193 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 194 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 194 &&? G "g_esc_u" + 194 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 195 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 195 &&? G "g_esc_u" + 195 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 196 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 196 &&? G "g_esc_u" + 196 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 197 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 197 &&? G "g_esc_u" + 197 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 198 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 198 &&? G "g_esc_u" + 198 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 199 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 199 &&? G "g_esc_u" + 199 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 200 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 200 &&? G "g_esc_u" + 200 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 201 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 201 &&? G "g_esc_u" + 201 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 202 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 202 &&? G "g_esc_u" + 202 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 203 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 203 &&? G "g_esc_u" + 203 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 204 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 204 &&? G "g_esc_u" + 204 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 205 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 205 &&? G "g_esc_u" + 205 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 206 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 206 &&? G "g_esc_u" + 206 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 207 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 207 &&? G "g_esc_u" + 207 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 208 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 208 &&? G "g_esc_u" + 208 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 209 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 209 &&? G "g_esc_u" + 209 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 210 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 210 &&? G "g_esc_u" + 210 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 211 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 211 &&? G "g_esc_u" + 211 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 212 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 212 &&? G "g_esc_u" + 212 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 213 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 213 &&? G "g_esc_u" + 213 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 214 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 214 &&? G "g_esc_u" + 214 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 215 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 215 &&? G "g_esc_u" + 215 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 216 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 216 &&? G "g_esc_u" + 216 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 217 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 217 &&? G "g_esc_u" + 217 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 218 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 218 &&? G "g_esc_u" + 218 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 219 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 219 &&? G "g_esc_u" + 219 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 220 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 220 &&? G "g_esc_u" + 220 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 221 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 221 &&? G "g_esc_u" + 221 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 222 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 222 &&? G "g_esc_u" + 222 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_u" + 223 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 223 &&? G "g_esc_u" + 223 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 224 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 224 &&? G "g_esc_u" + 224 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 225 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 225 &&? G "g_esc_u" + 225 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 226 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 226 &&? G "g_esc_u" + 226 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 227 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 227 &&? G "g_esc_u" + 227 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 228 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 228 &&? G "g_esc_u" + 228 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 229 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 229 &&? G "g_esc_u" + 229 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 230 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 230 &&? G "g_esc_u" + 230 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 231 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 231 &&? G "g_esc_u" + 231 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 232 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 232 &&? G "g_esc_u" + 232 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 233 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 233 &&? G "g_esc_u" + 233 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 234 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 234 &&? G "g_esc_u" + 234 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 235 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 235 &&? G "g_esc_u" + 235 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 236 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 236 &&? G "g_esc_u" + 236 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 237 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 237 &&? G "g_esc_u" + 237 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 238 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 238 &&? G "g_esc_u" + 238 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_u" + 239 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 239 &&? G "g_esc_u" + 239 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_u" + 240 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 240 &&? G "g_esc_u" + 240 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_u" + 241 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 241 &&? G "g_esc_u" + 241 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_u" + 242 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 242 &&? G "g_esc_u" + 242 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_u" + 243 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 243 &&? G "g_esc_u" + 243 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_u" + 244 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 244 &&? G "g_esc_u" + 244 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_u" + 245 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 245 &&? G "g_esc_u" + 245 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_u" + 246 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 246 &&? G "g_esc_u" + 246 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_u" + 247 ;;
     ASSERT (G "g_esc_u$b" <=? G "g_esc_u" + 247 &&? G "g_esc_u" + 247 + 1 <=? G "g_esc_u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [256] ;;
    (G "g_esc_us" ::= G "ret_galloc" + 0 ;;
     G "g_esc_us$b" ::= G "ret_galloc$b" ;;
     G "g_esc_us$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 0 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 0 &&? G "g_esc_us" + 0 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 1 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 1 &&? G "g_esc_us" + 1 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 2 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 2 &&? G "g_esc_us" + 2 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 3 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 3 &&? G "g_esc_us" + 3 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 4 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 4 &&? G "g_esc_us" + 4 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 5 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 5 &&? G "g_esc_us" + 5 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 6 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 6 &&? G "g_esc_us" + 6 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 7 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 7 &&? G "g_esc_us" + 7 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_us" + 8 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 8 &&? G "g_esc_us" + 8 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_us" + 9 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 9 &&? G "g_esc_us" + 9 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_us" + 10 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 10 &&? G "g_esc_us" + 10 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 11 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 11 &&? G "g_esc_us" + 11 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_us" + 12 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 12 &&? G "g_esc_us" + 12 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_us" + 13 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 13 &&? G "g_esc_us" + 13 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 14 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 14 &&? G "g_esc_us" + 14 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 15 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 15 &&? G "g_esc_us" + 15 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 16 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 16 &&? G "g_esc_us" + 16 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 17 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 17 &&? G "g_esc_us" + 17 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 18 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 18 &&? G "g_esc_us" + 18 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 19 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 19 &&? G "g_esc_us" + 19 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 20 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 20 &&? G "g_esc_us" + 20 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 21 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 21 &&? G "g_esc_us" + 21 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 22 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 22 &&? G "g_esc_us" + 22 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 23 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 23 &&? G "g_esc_us" + 23 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 24 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 24 &&? G "g_esc_us" + 24 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 25 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 25 &&? G "g_esc_us" + 25 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 26 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 26 &&? G "g_esc_us" + 26 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 27 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 27 &&? G "g_esc_us" + 27 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 28 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 28 &&? G "g_esc_us" + 28 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 29 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 29 &&? G "g_esc_us" + 29 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 30 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 30 &&? G "g_esc_us" + 30 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_esc_us" + 31 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 31 &&? G "g_esc_us" + 31 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_us" + 34 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 34 &&? G "g_esc_us" + 34 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_us" + 47 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 47 &&? G "g_esc_us" + 47 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_esc_us" + 92 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 92 &&? G "g_esc_us" + 92 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 192 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 192 &&? G "g_esc_us" + 192 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 193 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 193 &&? G "g_esc_us" + 193 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 194 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 194 &&? G "g_esc_us" + 194 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 195 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 195 &&? G "g_esc_us" + 195 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 196 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 196 &&? G "g_esc_us" + 196 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 197 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 197 &&? G "g_esc_us" + 197 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 198 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 198 &&? G "g_esc_us" + 198 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 199 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 199 &&? G "g_esc_us" + 199 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 200 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 200 &&? G "g_esc_us" + 200 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 201 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 201 &&? G "g_esc_us" + 201 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 202 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 202 &&? G "g_esc_us" + 202 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 203 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 203 &&? G "g_esc_us" + 203 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 204 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 204 &&? G "g_esc_us" + 204 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 205 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 205 &&? G "g_esc_us" + 205 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 206 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 206 &&? G "g_esc_us" + 206 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 207 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 207 &&? G "g_esc_us" + 207 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 208 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 208 &&? G "g_esc_us" + 208 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 209 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 209 &&? G "g_esc_us" + 209 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 210 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 210 &&? G "g_esc_us" + 210 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 211 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 211 &&? G "g_esc_us" + 211 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 212 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 212 &&? G "g_esc_us" + 212 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 213 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 213 &&? G "g_esc_us" + 213 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 214 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 214 &&? G "g_esc_us" + 214 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 215 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 215 &&? G "g_esc_us" + 215 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 216 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 216 &&? G "g_esc_us" + 216 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 217 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 217 &&? G "g_esc_us" + 217 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 218 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 218 &&? G "g_esc_us" + 218 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 219 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 219 &&? G "g_esc_us" + 219 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 220 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 220 &&? G "g_esc_us" + 220 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 221 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 221 &&? G "g_esc_us" + 221 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 222 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 222 &&? G "g_esc_us" + 222 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_esc_us" + 223 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 223 &&? G "g_esc_us" + 223 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 224 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 224 &&? G "g_esc_us" + 224 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 225 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 225 &&? G "g_esc_us" + 225 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 226 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 226 &&? G "g_esc_us" + 226 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 227 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 227 &&? G "g_esc_us" + 227 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 228 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 228 &&? G "g_esc_us" + 228 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 229 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 229 &&? G "g_esc_us" + 229 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 230 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 230 &&? G "g_esc_us" + 230 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 231 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 231 &&? G "g_esc_us" + 231 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 232 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 232 &&? G "g_esc_us" + 232 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 233 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 233 &&? G "g_esc_us" + 233 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 234 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 234 &&? G "g_esc_us" + 234 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 235 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 235 &&? G "g_esc_us" + 235 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 236 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 236 &&? G "g_esc_us" + 236 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 237 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 237 &&? G "g_esc_us" + 237 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 238 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 238 &&? G "g_esc_us" + 238 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_esc_us" + 239 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 239 &&? G "g_esc_us" + 239 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_us" + 240 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 240 &&? G "g_esc_us" + 240 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_us" + 241 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 241 &&? G "g_esc_us" + 241 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_us" + 242 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 242 &&? G "g_esc_us" + 242 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_us" + 243 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 243 &&? G "g_esc_us" + 243 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_us" + 244 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 244 &&? G "g_esc_us" + 244 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_us" + 245 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 245 &&? G "g_esc_us" + 245 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_us" + 246 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 246 &&? G "g_esc_us" + 246 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_esc_us" + 247 ;;
     ASSERT (G "g_esc_us$b" <=? G "g_esc_us" + 247 &&? G "g_esc_us" + 247 + 1 <=? G "g_esc_us$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [512] ;;
    (G "g_hexpair" ::= G "ret_galloc" + 0 ;;
     G "g_hexpair$b" ::= G "ret_galloc$b" ;;
     G "g_hexpair$e" ::= G "ret_galloc$e") ;;
    G "g_ti" ::= 0 ;;
    WHILE (G "g_ti" <? 256) (
      IF (G "g_ti" / 16 <? 10) (
        "$v" ::= 48 + G "g_ti" / 16 ;;
        "$a" ::= G "g_hexpair" + 2 * G "g_ti" ;;
        ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * G "g_ti" &&? G "g_hexpair" + 2 * G "g_ti" + 1 <=? G "g_hexpair$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        "$v" ::= 55 + G "g_ti" / 16 ;;
        "$a" ::= G "g_hexpair" + 2 * G "g_ti" ;;
        ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * G "g_ti" &&? G "g_hexpair" + 2 * G "g_ti" + 1 <=? G "g_hexpair$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
      IF (G "g_ti" % 16 <? 10) (
        "$v" ::= 48 + G "g_ti" % 16 ;;
        "$a" ::= G "g_hexpair" + (2 * G "g_ti" + 1) ;;
        ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + (2 * G "g_ti" + 1) &&? G "g_hexpair" + (2 * G "g_ti" + 1) + 1 <=? G "g_hexpair$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        "$v" ::= 55 + G "g_ti" % 16 ;;
        "$a" ::= G "g_hexpair" + (2 * G "g_ti" + 1) ;;
        ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + (2 * G "g_ti" + 1) &&? G "g_hexpair" + (2 * G "g_ti" + 1) + 1 <=? G "g_hexpair$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
      G "g_ti" ::= G "g_ti" + 1)) ;;
   CALL "galloc" [512] ;;
   (G "g_short_esc" ::= G "ret_galloc" + 0 ;;
    G "g_short_esc$b" ::= G "ret_galloc$b" ;;
    G "g_short_esc$e" ::= G "ret_galloc$e") ;;
   G "g_ti" ::= 0 ;;
   WHILE (G "g_ti" <? 512) (
     ("$v" ::= 32 ;;
      "$a" ::= G "g_short_esc" + G "g_ti" ;;
      ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + G "g_ti" &&? G "g_short_esc" + G "g_ti" + 1 <=? G "g_short_esc$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     G "g_ti" ::= G "g_ti" + 1) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_short_esc" + 16 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 16 &&? G "g_short_esc" + 16 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 98 ;;
    "$a" ::= G "g_short_esc" + 17 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 17 &&? G "g_short_esc" + 17 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_short_esc" + 18 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 18 &&? G "g_short_esc" + 18 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 116 ;;
    "$a" ::= G "g_short_esc" + 19 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 19 &&? G "g_short_esc" + 19 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_short_esc" + 20 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 20 &&? G "g_short_esc" + 20 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 110 ;;
    "$a" ::= G "g_short_esc" + 21 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 21 &&? G "g_short_esc" + 21 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_short_esc" + 24 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 24 &&? G "g_short_esc" + 24 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 102 ;;
    "$a" ::= G "g_short_esc" + 25 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 25 &&? G "g_short_esc" + 25 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_short_esc" + 26 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 26 &&? G "g_short_esc" + 26 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 114 ;;
    "$a" ::= G "g_short_esc" + 27 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 27 &&? G "g_short_esc" + 27 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_short_esc" + 68 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 68 &&? G "g_short_esc" + 68 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 34 ;;
    "$a" ::= G "g_short_esc" + 69 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 69 &&? G "g_short_esc" + 69 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_short_esc" + 94 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 94 &&? G "g_short_esc" + 94 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 47 ;;
    "$a" ::= G "g_short_esc" + 95 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 95 &&? G "g_short_esc" + 95 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_short_esc" + 184 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 184 &&? G "g_short_esc" + 184 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 92 ;;
    "$a" ::= G "g_short_esc" + 185 ;;
    ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 185 &&? G "g_short_esc" + 185 + 1 <=? G "g_short_esc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  CALL "well_formed" [G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
  IF (G "ret_well_formed" ==? 0) (
    G "h_kind" ::= 0) (
    G "h_kind" ::= 1 ;;
    CALL "malloc" [BV.add 64 (BV.mul 64 (G "$n") 6) 2] ;;
    (G "h_out" ::= G "ret_malloc" + 0 ;;
     G "h_out$b" ::= G "ret_malloc$b" ;;
     G "h_out$e" ::= G "ret_malloc$e") ;;
    CALL "esc_for" [6] ;;
    CALL "put_quoted" [G "h_out" + 0, G "h_out$b", G "h_out$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n", G "ret_esc_for" + 0, G "ret_esc_for$b", G "ret_esc_for$e"] ;;
    G "h_len" ::= G "ret_put_quoted" - G "h_out")

def well_formedBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? V "n") (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" <? 128) (
      "i" ::= V "i" + 1) (
      IF (V "c" >=? 194 &&? V "c" <=? 223) (
        WHEN (V "n" <=? V "i" + 1) (
          G "ret_well_formed" ::= 0 ;;
          RET) ;;
        ("$a" ::= V "s" + (V "i" + 1) ;;
         ASSERT (V "s$b" <=? V "s" + (V "i" + 1) &&? V "s" + (V "i" + 1) + 1 <=? V "s$e") ;;
         "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (BV.band 8 (V "c1") 192 !=? 128) (
          G "ret_well_formed" ::= 0 ;;
          RET) ;;
        "i" ::= V "i" + 2) (
        IF (V "c" >=? 224 &&? V "c" <=? 239) (
          WHEN (V "n" <=? V "i" + 2) (
            G "ret_well_formed" ::= 0 ;;
            RET) ;;
          ("$a" ::= V "s" + (V "i" + 1) ;;
           ASSERT (V "s$b" <=? V "s" + (V "i" + 1) &&? V "s" + (V "i" + 1) + 1 <=? V "s$e") ;;
           "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (BV.band 8 (V "c1") 192 !=? 128) (
            G "ret_well_formed" ::= 0 ;;
            RET) ;;
          ("$a" ::= V "s" + (V "i" + 2) ;;
           ASSERT (V "s$b" <=? V "s" + (V "i" + 2) &&? V "s" + (V "i" + 2) + 1 <=? V "s$e") ;;
           "c2" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (BV.band 8 (V "c2") 192 !=? 128) (
            G "ret_well_formed" ::= 0 ;;
            RET) ;;
          WHEN (V "c" ==? 224 &&? V "c1" <? 160) (
            G "ret_well_formed" ::= 0 ;;
            RET) ;;
          WHEN (V "c" ==? 237 &&? V "c1" >=? 160) (
            G "ret_well_formed" ::= 0 ;;
            RET) ;;
          "i" ::= V "i" + 3) (
          IF (V "c" >=? 240 &&? V "c" <=? 244) (
            WHEN (V "n" <=? V "i" + 3) (
              G "ret_well_formed" ::= 0 ;;
              RET) ;;
            ("$a" ::= V "s" + (V "i" + 1) ;;
             ASSERT (V "s$b" <=? V "s" + (V "i" + 1) &&? V "s" + (V "i" + 1) + 1 <=? V "s$e") ;;
             "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (BV.band 8 (V "c1") 192 !=? 128) (
              G "ret_well_formed" ::= 0 ;;
              RET) ;;
            ("$a" ::= V "s" + (V "i" + 2) ;;
             ASSERT (V "s$b" <=? V "s" + (V "i" + 2) &&? V "s" + (V "i" + 2) + 1 <=? V "s$e") ;;
             "c2" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (BV.band 8 (V "c2") 192 !=? 128) (
              G "ret_well_formed" ::= 0 ;;
              RET) ;;
            ("$a" ::= V "s" + (V "i" + 3) ;;
             ASSERT (V "s$b" <=? V "s" + (V "i" + 3) &&? V "s" + (V "i" + 3) + 1 <=? V "s$e") ;;
             "c3" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (BV.band 8 (V "c3") 192 !=? 128) (
              G "ret_well_formed" ::= 0 ;;
              RET) ;;
            WHEN (V "c" ==? 240 &&? V "c1" <? 144) (
              G "ret_well_formed" ::= 0 ;;
              RET) ;;
            WHEN (V "c" ==? 244 &&? V "c1" >=? 144) (
              G "ret_well_formed" ::= 0 ;;
              RET) ;;
            "i" ::= V "i" + 4) (
            G "ret_well_formed" ::= 0 ;;
            RET))))) ;;
  G "ret_well_formed" ::= 1 ;;
  RET

def esc_forBody : Cmd :=
  IF (BV.band 32 (V "flg") 2 !=? 0) (
    IF (BV.band 32 (V "flg") 4 !=? 0) (
      (G "ret_esc_for" ::= G "g_esc_us" + 0 ;;
       G "ret_esc_for$b" ::= G "g_esc_us$b" ;;
       G "ret_esc_for$e" ::= G "g_esc_us$e") ;;
      RET) (
      (G "ret_esc_for" ::= G "g_esc_u" + 0 ;;
       G "ret_esc_for$b" ::= G "g_esc_u$b" ;;
       G "ret_esc_for$e" ::= G "g_esc_u$e") ;;
      RET)) (
    IF (BV.band 32 (V "flg") 4 !=? 0) (
      (G "ret_esc_for" ::= G "g_esc_ds" + 0 ;;
       G "ret_esc_for$b" ::= G "g_esc_ds$b" ;;
       G "ret_esc_for$e" ::= G "g_esc_ds$e") ;;
      RET) (
      (G "ret_esc_for" ::= G "g_esc_d" + 0 ;;
       G "ret_esc_for$b" ::= G "g_esc_d$b" ;;
       G "ret_esc_for$e" ::= G "g_esc_d$e") ;;
      RET))

def put_quotedBody : Cmd :=
  ("e" ::= V "str" + V "len" ;;
   "e$b" ::= V "str$b" ;;
   "e$e" ::= V "str$e") ;;
  ("$v" ::= 34 ;;
   "$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("cur" ::= V "cur" + 1 ;;
   "cur$b" ::= V "cur$b" ;;
   "cur$e" ::= V "cur$e") ;;
  "st" ::= 1 ;;
  WHILE (V "st" !=? 0) (
    IF (V "st" ==? 1) (
      "stop" ::= -1 ;;
      WHILE (V "stop" ==? -1 &&? V "e" - V "str" >=? 16) (
        "i" ::= 0 ;;
        WHILE (V "i" <? 16 &&? V "stop" ==? -1) (
          (("$a" ::= V "str" + V "i" ;;
            ASSERT (V "str$b" <=? V "str" + V "i" &&? V "str" + V "i" + 1 <=? V "str$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           "$a" ::= V "esct" + V "c" ;;
           ASSERT (V "esct$b" <=? V "esct" + V "c" &&? V "esct" + V "c" + 1 <=? V "esct$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "x" !=? 0) ("stop" ::= V "i") ("i" ::= V "i" + 1)) ;;
        WHEN (V "stop" ==? -1) (
          CALL "memcpy" [V "cur" + 0, V "cur$b", V "cur$e", V "str" + 0, V "str$b", V "str$e", 16] ;;
          ("cur" ::= V "cur" + 16 ;;
           "cur$b" ::= V "cur$b" ;;
           "cur$e" ::= V "cur$e") ;;
          "str" ::= V "str" + 16 ;;
          "str$b" ::= V "str$b" ;;
          "str$e" ::= V "str$e")) ;;
      WHILE (V "stop" ==? -1 &&? V "e" - V "str" >=? 4) (
        "i" ::= 0 ;;
        WHILE (V "i" <? 4 &&? V "stop" ==? -1) (
          (("$a" ::= V "str" + V "i" ;;
            ASSERT (V "str$b" <=? V "str" + V "i" &&? V "str" + V "i" + 1 <=? V "str$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           "$a" ::= V "esct" + V "c" ;;
           ASSERT (V "esct$b" <=? V "esct" + V "c" &&? V "esct" + V "c" + 1 <=? V "esct$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "x" !=? 0) ("stop" ::= V "i") ("i" ::= V "i" + 1)) ;;
        WHEN (V "stop" ==? -1) (
          CALL "memcpy" [V "cur" + 0, V "cur$b", V "cur$e", V "str" + 0, V "str$b", V "str$e", 4] ;;
          ("cur" ::= V "cur" + 4 ;;
           "cur$b" ::= V "cur$b" ;;
           "cur$e" ::= V "cur$e") ;;
          "str" ::= V "str" + 4 ;;
          "str$b" ::= V "str$b" ;;
          "str$e" ::= V "str$e")) ;;
      WHILE (V "stop" ==? -1 &&? V "str" <? V "e") (
        (("$a" ::= V "str" + 0 ;;
          ASSERT (V "str$b" <=? V "str" + 0 &&? V "str" + 0 + 1 <=? V "str$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         "$a" ::= V "esct" + V "c" ;;
         ASSERT (V "esct$b" <=? V "esct" + V "c" &&? V "esct" + V "c" + 1 <=? V "esct$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "x" !=? 0) (
          "stop" ::= 0) (
          ("$a" ::= V "str" + 0 ;;
           ASSERT (V "str$b" <=? V "str" + 0 &&? V "str" + 0 + 1 <=? V "str$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$v" ::= V "c" ;;
           "$a" ::= V "cur" + 0 ;;
           ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("cur" ::= V "cur" + 1 ;;
           "cur$b" ::= V "cur$b" ;;
           "cur$e" ::= V "cur$e") ;;
          "str" ::= V "str" + 1 ;;
          "str$b" ::= V "str$b" ;;
          "str$e" ::= V "str$e")) ;;
      IF (V "stop" ==? -1) (
        ("$v" ::= 34 ;;
         "$a" ::= V "cur" + 0 ;;
         ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("cur" ::= V "cur" + 1 ;;
         "cur$b" ::= V "cur$b" ;;
         "cur$e" ::= V "cur$e") ;;
        (G "ret_put_quoted" ::= V "cur" + 0 ;;
         G "ret_put_quoted$b" ::= V "cur$b" ;;
         G "ret_put_quoted$e" ::= V "cur$e") ;;
        RET) (
        CALL "memcpy" [V "cur" + 0, V "cur$b", V "cur$e", V "str" + 0, V "str$b", V "str$e", V "stop"] ;;
        ("cur" ::= V "cur" + V "stop" ;;
         "cur$b" ::= V "cur$b" ;;
         "cur$e" ::= V "cur$e") ;;
        ("str" ::= V "str" + V "stop" ;;
         "str$b" ::= V "str$b" ;;
         "str$e" ::= V "str$e") ;;
        "st" ::= 2)) (
      IF (V "str" <? V "e") (
        (("$a" ::= V "str" + 0 ;;
          ASSERT (V "str$b" <=? V "str" + 0 &&? V "str" + 0 + 1 <=? V "str$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         "$a" ::= V "esct" + V "c" ;;
         ASSERT (V "esct$b" <=? V "esct" + V "c" &&? V "esct" + V "c" + 1 <=? V "esct$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "x" ==? 0) (
          ("$a" ::= V "str" + 0 ;;
           ASSERT (V "str$b" <=? V "str" + 0 &&? V "str" + 0 + 1 <=? V "str$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$v" ::= V "c" ;;
           "$a" ::= V "cur" + 0 ;;
           ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("cur" ::= V "cur" + 1 ;;
           "cur$b" ::= V "cur$b" ;;
           "cur$e" ::= V "cur$e") ;;
          ("str" ::= V "str" + 1 ;;
           "str$b" ::= V "str$b" ;;
           "str$e" ::= V "str$e") ;;
          "st" ::= 1) (
          IF (V "x" ==? 1) (
            ("$a" ::= V "str" + 0 ;;
             ASSERT (V "str$b" <=? V "str" + 0 &&? V "str" + 0 + 1 <=? V "str$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$a" ::= G "g_short_esc" + 2 * V "c" ;;
             ASSERT (G "g_short_esc$b" <=? G "g_short_esc" + 2 * V "c" &&? G "g_short_esc" + 2 * V "c" + 2 <=? G "g_short_esc$e") ;;
             "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= V "y" ;;
             "$a" ::= V "cur" + 0 ;;
             ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             SKIP) ;;
            ("cur" ::= V "cur" + 2 ;;
             "cur$b" ::= V "cur$b" ;;
             "cur$e" ::= V "cur$e") ;;
            "str" ::= V "str" + 1 ;;
            "str$b" ::= V "str$b" ;;
            "str$e" ::= V "str$e") (
            IF (V "x" ==? 2) (
              ("$v" ::= 808482140 ;;
               "$a" ::= V "cur" + 0 ;;
               ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 4 <=? V "cur$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               SKIP) ;;
              ("$a" ::= V "str" + 0 ;;
               ASSERT (V "str$b" <=? V "str" + 0 &&? V "str" + 0 + 1 <=? V "str$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              (("$a" ::= G "g_hexpair" + 2 * V "c" ;;
                ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * V "c" &&? G "g_hexpair" + 2 * V "c" + 2 <=? G "g_hexpair$e") ;;
                "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
               "$v" ::= V "y" ;;
               "$a" ::= V "cur" + 4 ;;
               ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 2 <=? V "cur$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               SKIP) ;;
              ("cur" ::= V "cur" + 6 ;;
               "cur$b" ::= V "cur$b" ;;
               "cur$e" ::= V "cur$e") ;;
              "str" ::= V "str" + 1 ;;
              "str$b" ::= V "str$b" ;;
              "str$e" ::= V "str$e") (
              IF (V "x" ==? 3) (
                ("$a" ::= V "str" + 0 ;;
                 ASSERT (V "str$b" <=? V "str" + 0 &&? V "str" + 0 + 1 <=? V "str$e") ;;
                 "a" ::= A "mem" (V "$a") + 256 * 0) ;;
                ("$a" ::= V "str" + 1 ;;
                 ASSERT (V "str$b" <=? V "str" + 1 &&? V "str" + 1 + 1 <=? V "str$e") ;;
                 "b" ::= A "mem" (V "$a") + 256 * 0) ;;
                "u" ::= BV.cast 16 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "a") 31) 6) (BV.band 32 (V "b") 63)) ;;
                ("$v" ::= 30044 ;;
                 "$a" ::= V "cur" + 0 ;;
                 ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 SKIP) ;;
                (("$a" ::= G "g_hexpair" + 2 * BV.lshr 32 (V "u") 8 ;;
                  ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * BV.lshr 32 (V "u") 8 &&? G "g_hexpair" + 2 * BV.lshr 32 (V "u") 8 + 2 <=? G "g_hexpair$e") ;;
                  "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                 "$v" ::= V "y" ;;
                 "$a" ::= V "cur" + 2 ;;
                 ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 2 <=? V "cur$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 SKIP) ;;
                (("$a" ::= G "g_hexpair" + 2 * BV.band 32 (V "u") 255 ;;
                  ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * BV.band 32 (V "u") 255 &&? G "g_hexpair" + 2 * BV.band 32 (V "u") 255 + 2 <=? G "g_hexpair$e") ;;
                  "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                 "$v" ::= V "y" ;;
                 "$a" ::= V "cur" + 4 ;;
                 ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 2 <=? V "cur$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 SKIP) ;;
                ("cur" ::= V "cur" + 6 ;;
                 "cur$b" ::= V "cur$b" ;;
                 "cur$e" ::= V "cur$e") ;;
                "str" ::= V "str" + 2 ;;
                "str$b" ::= V "str$b" ;;
                "str$e" ::= V "str$e") (
                IF (V "x" ==? 4) (
                  ("$a" ::= V "str" + 0 ;;
                   ASSERT (V "str$b" <=? V "str" + 0 &&? V "str" + 0 + 1 <=? V "str$e") ;;
                   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
                  ("$a" ::= V "str" + 1 ;;
                   ASSERT (V "str$b" <=? V "str" + 1 &&? V "str" + 1 + 1 <=? V "str$e") ;;
                   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
                  ("$a" ::= V "str" + 2 ;;
                   ASSERT (V "str$b" <=? V "str" + 2 &&? V "str" + 2 + 1 <=? V "str$e") ;;
                   "d" ::= A "mem" (V "$a") + 256 * 0) ;;
                  "u" ::= BV.cast 16 (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "a") 15) 12) (BV.shl 32 (BV.band 32 (V "b") 63) 6)) (BV.band 32 (V "d") 63)) ;;
                  ("$v" ::= 30044 ;;
                   "$a" ::= V "cur" + 0 ;;
                   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   SKIP) ;;
                  (("$a" ::= G "g_hexpair" + 2 * BV.lshr 32 (V "u") 8 ;;
                    ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * BV.lshr 32 (V "u") 8 &&? G "g_hexpair" + 2 * BV.lshr 32 (V "u") 8 + 2 <=? G "g_hexpair$e") ;;
                    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                   "$v" ::= V "y" ;;
                   "$a" ::= V "cur" + 2 ;;
                   ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 2 <=? V "cur$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   SKIP) ;;
                  (("$a" ::= G "g_hexpair" + 2 * BV.band 32 (V "u") 255 ;;
                    ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * BV.band 32 (V "u") 255 &&? G "g_hexpair" + 2 * BV.band 32 (V "u") 255 + 2 <=? G "g_hexpair$e") ;;
                    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                   "$v" ::= V "y" ;;
                   "$a" ::= V "cur" + 4 ;;
                   ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 2 <=? V "cur$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   SKIP) ;;
                  ("cur" ::= V "cur" + 6 ;;
                   "cur$b" ::= V "cur$b" ;;
                   "cur$e" ::= V "cur$e") ;;
                  "str" ::= V "str" + 3 ;;
                  "str$b" ::= V "str$b" ;;
                  "str$e" ::= V "str$e") (
                  WHEN (V "x" ==? 5) (
                    ("$a" ::= V "str" + 0 ;;
                     ASSERT (V "str$b" <=? V "str" + 0 &&? V "str" + 0 + 1 <=? V "str$e") ;;
                     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
                    ("$a" ::= V "str" + 1 ;;
                     ASSERT (V "str$b" <=? V "str" + 1 &&? V "str" + 1 + 1 <=? V "str$e") ;;
                     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
                    ("$a" ::= V "str" + 2 ;;
                     ASSERT (V "str$b" <=? V "str" + 2 &&? V "str" + 2 + 1 <=? V "str$e") ;;
                     "d" ::= A "mem" (V "$a") + 256 * 0) ;;
                    ("$a" ::= V "str" + 3 ;;
                     ASSERT (V "str$b" <=? V "str" + 3 &&? V "str" + 3 + 1 <=? V "str$e") ;;
                     "f" ::= A "mem" (V "$a") + 256 * 0) ;;
                    "u" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "a") 7) 18) (BV.shl 32 (BV.band 32 (V "b") 63) 12)) (BV.shl 32 (BV.band 32 (V "d") 63) 6)) (BV.band 32 (V "f") 63) ;;
                    "u" ::= BV.sub 32 (V "u") 65536 ;;
                    "hi" ::= BV.add 32 (BV.lshr 32 (V "u") 10) 55296 ;;
                    "lo" ::= BV.add 32 (BV.band 32 (V "u") 1023) 56320 ;;
                    ("$v" ::= 30044 ;;
                     "$a" ::= V "cur" + 0 ;;
                     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                     SKIP) ;;
                    (("$a" ::= G "g_hexpair" + 2 * BV.lshr 32 (V "hi") 8 ;;
                      ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * BV.lshr 32 (V "hi") 8 &&? G "g_hexpair" + 2 * BV.lshr 32 (V "hi") 8 + 2 <=? G "g_hexpair$e") ;;
                      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                     "$v" ::= V "y" ;;
                     "$a" ::= V "cur" + 2 ;;
                     ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 2 <=? V "cur$e") ;;
                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                     SKIP) ;;
                    (("$a" ::= G "g_hexpair" + 2 * BV.band 32 (V "hi") 255 ;;
                      ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * BV.band 32 (V "hi") 255 &&? G "g_hexpair" + 2 * BV.band 32 (V "hi") 255 + 2 <=? G "g_hexpair$e") ;;
                      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                     "$v" ::= V "y" ;;
                     "$a" ::= V "cur" + 4 ;;
                     ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 2 <=? V "cur$e") ;;
                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                     SKIP) ;;
                    ("$v" ::= 30044 ;;
                     "$a" ::= V "cur" + 6 ;;
                     ASSERT (V "cur$b" <=? V "cur" + 6 &&? V "cur" + 6 + 2 <=? V "cur$e") ;;
                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                     SKIP) ;;
                    (("$a" ::= G "g_hexpair" + 2 * BV.lshr 32 (V "lo") 8 ;;
                      ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * BV.lshr 32 (V "lo") 8 &&? G "g_hexpair" + 2 * BV.lshr 32 (V "lo") 8 + 2 <=? G "g_hexpair$e") ;;
                      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                     "$v" ::= V "y" ;;
                     "$a" ::= V "cur" + 8 ;;
                     ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 2 <=? V "cur$e") ;;
                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                     SKIP) ;;
                    (("$a" ::= G "g_hexpair" + 2 * BV.band 32 (V "lo") 255 ;;
                      ASSERT (G "g_hexpair$b" <=? G "g_hexpair" + 2 * BV.band 32 (V "lo") 255 &&? G "g_hexpair" + 2 * BV.band 32 (V "lo") 255 + 2 <=? G "g_hexpair$e") ;;
                      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                     "$v" ::= V "y" ;;
                     "$a" ::= V "cur" + 10 ;;
                     ASSERT (V "cur$b" <=? V "cur" + 10 &&? V "cur" + 10 + 2 <=? V "cur$e") ;;
                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                     SKIP) ;;
                    ("cur" ::= V "cur" + 12 ;;
                     "cur$b" ::= V "cur$b" ;;
                     "cur$e" ::= V "cur$e") ;;
                    "str" ::= V "str" + 4 ;;
                    "str$b" ::= V "str$b" ;;
                    "str$e" ::= V "str$e"))))))) (
        ("$v" ::= 34 ;;
         "$a" ::= V "cur" + 0 ;;
         ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("cur" ::= V "cur" + 1 ;;
         "cur$b" ::= V "cur$b" ;;
         "cur$e" ::= V "cur$e") ;;
        (G "ret_put_quoted" ::= V "cur" + 0 ;;
         G "ret_put_quoted$b" ::= V "cur$b" ;;
         G "ret_put_quoted$e" ::= V "cur$e") ;;
        RET)))

/-- `put_quoted` of the library code on the whole input, with the escape table
for flags 6 (every non-ASCII character as `\uXXXX`, and `/` escaped), into a
buffer of exactly `len * 6 + 2` bytes from `malloc`, the size it needs. Text that is not well-formed is not written. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("g_ti" : GVar), ("g_esc_d" : GVar), ("g_esc_d$b" : GVar), ("g_esc_d$e" : GVar), ("g_esc_ds" : GVar), ("g_esc_ds$b" : GVar), ("g_esc_ds$e" : GVar), ("g_esc_u" : GVar), ("g_esc_u$b" : GVar), ("g_esc_u$e" : GVar), ("g_esc_us" : GVar), ("g_esc_us$b" : GVar), ("g_esc_us$e" : GVar), ("g_hexpair" : GVar), ("g_hexpair$b" : GVar), ("g_hexpair$e" : GVar), ("g_short_esc" : GVar), ("g_short_esc$b" : GVar), ("g_short_esc$e" : GVar), ("g_duo" : GVar), ("g_duo$b" : GVar), ("g_duo$e" : GVar), ("g_wmsgs" : GVar), ("g_wmsgs$b" : GVar), ("g_wmsgs$e" : GVar), ("ret_esc_for" : GVar), ("ret_esc_for$b" : GVar), ("ret_esc_for$e" : GVar), ("ret_put_quoted" : GVar), ("ret_put_quoted$b" : GVar), ("ret_put_quoted$e" : GVar), ("ret_dig8" : GVar), ("ret_dig8$b" : GVar), ("ret_dig8$e" : GVar), ("ret_dig4" : GVar), ("ret_dig4$b" : GVar), ("ret_dig4$e" : GVar), ("ret_dig_upto8" : GVar), ("ret_dig_upto8$b" : GVar), ("ret_dig_upto8$e" : GVar), ("ret_dig5to8" : GVar), ("ret_dig5to8$b" : GVar), ("ret_dig5to8$e" : GVar), ("ret_put_u64" : GVar), ("ret_put_u64$b" : GVar), ("ret_put_u64$e" : GVar), ("ret_put_number" : GVar), ("ret_put_number$b" : GVar), ("ret_put_number$e" : GVar), ("ret_put_null" : GVar), ("ret_put_null$b" : GVar), ("ret_put_null$e" : GVar), ("ret_put_bool" : GVar), ("ret_put_bool$b" : GVar), ("ret_put_bool$e" : GVar), ("ret_write_one" : GVar), ("ret_write_one$b" : GVar), ("ret_write_one$e" : GVar), ("ret_write_doc_flat" : GVar), ("ret_write_doc_flat$b" : GVar), ("ret_write_doc_flat$e" : GVar), ("ret_write_any" : GVar), ("ret_write_any$b" : GVar), ("ret_write_any$e" : GVar), ("ret_ceil_to" : GVar), ("ret_well_formed" : GVar), ("ret_load_le" : GVar), ("h_kind" : GVar), ("h_len" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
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
    ("main", proc [] ["$a", "$v"] mainBody),
    ("well_formed", proc ["s", "s$b", "s$e", "n"] ["i", "c", "c1", "c2", "c3", "$a", "$v"] well_formedBody),
    ("esc_for", proc ["flg"] ["$a", "$v"] esc_forBody),
    ("put_quoted", proc ["cur", "cur$b", "cur$e", "str", "str$b", "str$e", "len", "esct", "esct$b", "esct$e"] [("e" : Var), ("e$b" : Var), ("e$e" : Var), ("st" : Var), ("stop" : Var), ("i" : Var), ("c" : Var), ("x" : Var), ("y" : Var), ("a" : Var), ("b" : Var), ("d" : Var), ("f" : Var), ("u" : Var), ("hi" : Var), ("lo" : Var), ("$a" : Var), ("$v" : Var)] put_quotedBody)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `8192` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 8192 ≤ σ.gv "mem_cap"

/-- The harness's further assumption on the entry state (the API's
documented precondition, or room for what the harness allocates). -/
def contract : Assn := fun σ =>
  1 + (8) * σ.gv "$n" + 8192 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T430
