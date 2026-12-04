/-
  memsafe benchmark `memsafe_669`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T669Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T669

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
   (CALL "galloc" [200] ;;
    (G "g_duo" ::= G "ret_galloc" + 0 ;;
     G "g_duo$b" ::= G "ret_galloc$b" ;;
     G "g_duo$e" ::= G "ret_galloc$e") ;;
    G "g_ti" ::= 0 ;;
    WHILE (G "g_ti" <? 100) (
      ("$v" ::= 48 + G "g_ti" / 10 ;;
       "$a" ::= G "g_duo" + 2 * G "g_ti" ;;
       ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * G "g_ti" &&? G "g_duo" + 2 * G "g_ti" + 1 <=? G "g_duo$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 48 + G "g_ti" % 10 ;;
       "$a" ::= G "g_duo" + (2 * G "g_ti" + 1) ;;
       ASSERT (G "g_duo$b" <=? G "g_duo" + (2 * G "g_ti" + 1) &&? G "g_duo" + (2 * G "g_ti" + 1) + 1 <=? G "g_duo$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "g_ti" ::= G "g_ti" + 1)) ;;
   (CALL "galloc" [4] ;;
    (G "g_wmsgs" ::= G "ret_galloc" + 0 ;;
     G "g_wmsgs$b" ::= G "ret_galloc$b" ;;
     G "g_wmsgs$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_wmsgs" + 1 ;;
     ASSERT (G "g_wmsgs$b" <=? G "g_wmsgs" + 1 &&? G "g_wmsgs" + 1 + 1 <=? G "g_wmsgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_wmsgs" + 2 ;;
     ASSERT (G "g_wmsgs$b" <=? G "g_wmsgs" + 2 &&? G "g_wmsgs" + 2 + 1 <=? G "g_wmsgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_wmsgs" + 3 ;;
     ASSERT (G "g_wmsgs$b" <=? G "g_wmsgs" + 3 &&? G "g_wmsgs" + 3 + 1 <=? G "g_wmsgs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [40] ;;
    (G "g_stk" ::= G "ret_galloc" + 0 ;;
     G "g_stk$b" ::= G "ret_galloc$b" ;;
     G "g_stk$e" ::= G "ret_galloc$e") ;;
    CALL "galloc" [40] ;;
    (G "g_cnt" ::= G "ret_galloc" + 0 ;;
     G "g_cnt$b" ::= G "ret_galloc$b" ;;
     G "g_cnt$e" ::= G "ret_galloc$e") ;;
    CALL "galloc" [20] ;;
    (G "g_obj" ::= G "ret_galloc" + 0 ;;
     G "g_obj$b" ::= G "ret_galloc$b" ;;
     G "g_obj$e" ::= G "ret_galloc$e") ;;
    CALL "galloc" [2] ;;
    (G "g_key" ::= G "ret_galloc" + 0 ;;
     G "g_key$b" ::= G "ret_galloc$b" ;;
     G "g_key$e" ::= G "ret_galloc$e") ;;
    "$v" ::= 107 ;;
    "$a" ::= G "g_key" + 0 ;;
    ASSERT (G "g_key$b" <=? G "g_key" + 0 &&? G "g_key" + 0 + 1 <=? G "g_key$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "make_tree" [G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
   CALL "malloc" [64] ;;
   (G "h_doc" ::= G "ret_malloc" + 0 ;;
    G "h_doc$b" ::= G "ret_malloc$b" ;;
    G "h_doc$e" ::= G "ret_malloc$e") ;;
   ("$v" ::= G "g_vals" ;;
    "$a" ::= G "h_doc" + 0 ;;
    ASSERT (G "h_doc$b" <=? G "h_doc" + 0 &&? G "h_doc" + 0 + 8 <=? G "h_doc$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "g_vals$b" ;;
    "mend"⟦V "$a"⟧ ::= G "g_vals$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   (("$v" ::= 1 ;;
     "$a" ::= G "h_doc" + 8 ;;
     ASSERT (G "h_doc$b" <=? G "h_doc" + 8 &&? G "h_doc" + 8 + 8 <=? G "h_doc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "h_doc" + 16 ;;
     ASSERT (G "h_doc$b" <=? G "h_doc" + 16 &&? G "h_doc" + 16 + 8 <=? G "h_doc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "h_doc" + 24 ;;
     ASSERT (G "h_doc$b" <=? G "h_doc" + 24 &&? G "h_doc" + 24 + 8 <=? G "h_doc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    (G "h_t" ::= 0 ;;
     G "h_t$b" ::= 0 ;;
     G "h_t$e" ::= 0) ;;
    "$v" ::= G "h_t" ;;
    "$a" ::= G "h_doc" + 32 ;;
    ASSERT (G "h_doc$b" <=? G "h_doc" + 32 &&? G "h_doc" + 32 + 8 <=? G "h_doc$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "h_t$b" ;;
    "mend"⟦V "$a"⟧ ::= G "h_t$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$v" ::= G "$n" ;;
    "$a" ::= G "h_doc" + 40 ;;
    ASSERT (G "h_doc$b" <=? G "h_doc" + 40 &&? G "h_doc" + 40 + 8 <=? G "h_doc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= G "g_nv" ;;
    "$a" ::= G "h_doc" + 48 ;;
    ASSERT (G "h_doc$b" <=? G "h_doc" + 48 &&? G "h_doc" + 48 + 8 <=? G "h_doc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   (G "h_t" ::= 0 ;;
    G "h_t$b" ::= 0 ;;
    G "h_t$e" ::= 0) ;;
   ("$v" ::= G "h_t" ;;
    "$a" ::= G "h_doc" + 56 ;;
    ASSERT (G "h_doc$b" <=? G "h_doc" + 56 &&? G "h_doc" + 56 + 8 <=? G "h_doc$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "h_t$b" ;;
    "mend"⟦V "$a"⟧ ::= G "h_t$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   CALL "alloca" [8] ;;
   (G "h_lenp" ::= G "ret_alloca" + 0 ;;
    G "h_lenp$b" ::= G "ret_alloca$b" ;;
    G "h_lenp$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [16] ;;
   (G "h_err" ::= G "ret_alloca" + 0 ;;
    G "h_err$b" ::= G "ret_alloca$b" ;;
    G "h_err$e" ::= G "ret_alloca$e") ;;
   CALL "write_any" [G "h_doc" + 0, G "h_doc$b", G "h_doc$e", 2, 0, 0, 0, G "h_lenp" + 0, G "h_lenp$b", G "h_lenp$e", G "h_err" + 0, G "h_err$b", G "h_err$e"] ;;
   (G "h_out" ::= G "ret_write_any" + 0 ;;
    G "h_out$b" ::= G "ret_write_any$b" ;;
    G "h_out$e" ::= G "ret_write_any$e") ;;
   IF (G "h_out" ==? 0) (
     G "h_kind" ::= 1 ;;
     "$a" ::= G "h_err" + 0 ;;
     ASSERT (G "h_err$b" <=? G "h_err" + 0 &&? G "h_err" + 0 + 4 <=? G "h_err$e") ;;
     G "h_code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) (
     G "h_kind" ::= 2 ;;
     "$a" ::= G "h_lenp" + 0 ;;
     ASSERT (G "h_lenp$b" <=? G "h_lenp" + 0 &&? G "h_lenp" + 0 + 8 <=? G "h_lenp$e") ;;
     G "h_len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0))))))))) ;;
  G "stk_top" ::= V "$sp"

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

def load_leBody : Cmd :=
  "v" ::= 0 ;;
  "k" ::= 7 ;;
  WHILE (V "k" >=? 0) (
    ("$a" ::= V "p" + V "k" ;;
     ASSERT (V "p$b" <=? V "p" + V "k" &&? V "p" + V "k" + 1 <=? V "p$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    "v" ::= BV.bor 64 (BV.shl 64 (V "v") 8) (V "b") ;;
    "k" ::= V "k" - 1) ;;
  G "ret_load_le" ::= V "v" ;;
  RET

def close_levelBody : Cmd :=
  ("$a" ::= G "g_stk" + 8 * V "k" ;;
   ASSERT (G "g_stk$b" <=? G "g_stk" + 8 * V "k" &&? G "g_stk" + 8 * V "k" + 8 <=? G "g_stk$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= G "g_cnt" + 8 * V "k" ;;
   ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "k" &&? G "g_cnt" + 8 * V "k" + 8 <=? G "g_cnt$e") ;;
   "cn" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= G "g_obj" + 4 * V "k" ;;
   ASSERT (G "g_obj$b" <=? G "g_obj" + 4 * V "k" &&? G "g_obj" + 4 * V "k" + 4 <=? G "g_obj$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (V "o" !=? 0) (
    "$v" ::= BV.bor 64 (BV.shl 64 (V "cn") 8) 7 ;;
    "$a" ::= G "g_vals" + 16 * V "c" ;;
    ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * V "c" &&? G "g_vals" + 16 * V "c" + 8 <=? G "g_vals$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) (
    "$v" ::= BV.bor 64 (BV.shl 64 (V "cn") 8) 6 ;;
    "$a" ::= G "g_vals" + 16 * V "c" ;;
    ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * V "c" &&? G "g_vals" + 16 * V "c" + 8 <=? G "g_vals$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  "$v" ::= BV.mul 64 (BV.sub 64 (G "g_nv") (V "c")) 16 ;;
  "$a" ::= G "g_vals" + (16 * V "c" + 8) ;;
  ASSERT (G "g_vals$b" <=? G "g_vals" + (16 * V "c" + 8) &&? G "g_vals" + (16 * V "c" + 8) + 8 <=? G "g_vals$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def make_treeBody : Cmd :=
  "d" ::= 0 ;;
  "i" ::= 1 ;;
  CALL "malloc" [BV.mul 64 (BV.add 64 (BV.mul 64 2 (V "n")) 2) 16] ;;
  (G "g_vals" ::= G "ret_malloc" + 0 ;;
   G "g_vals$b" ::= G "ret_malloc$b" ;;
   G "g_vals$e" ::= G "ret_malloc$e") ;;
  ("$v" ::= 0 ;;
   "$a" ::= G "g_stk" + 0 ;;
   ASSERT (G "g_stk$b" <=? G "g_stk" + 0 &&? G "g_stk" + 0 + 8 <=? G "g_stk$e") ;;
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
   "$a" ::= G "g_cnt" + 0 ;;
   ASSERT (G "g_cnt$b" <=? G "g_cnt" + 0 &&? G "g_cnt" + 0 + 8 <=? G "g_cnt$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  "o" ::= 0 ;;
  WHEN (V "n" >? 0) (
    ("$a" ::= V "in" + 0 ;;
     ASSERT (V "in$b" <=? V "in" + 0 &&? V "in" + 0 + 1 <=? V "in$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 8 (V "b") 1 !=? 0) ("o" ::= 1)) ;;
  ("$v" ::= V "o" ;;
   "$a" ::= G "g_obj" + 0 ;;
   ASSERT (G "g_obj$b" <=? G "g_obj" + 0 &&? G "g_obj" + 0 + 4 <=? G "g_obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "g_nv" ::= 1 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "i" <? V "n") (
    ("$a" ::= V "in" + V "i" ;;
     ASSERT (V "in$b" <=? V "in" + V "i" &&? V "in" + V "i" + 1 <=? V "in$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    "t" ::= BV.band 8 (V "b") 7 ;;
    IF (V "t" ==? 7) (
      WHEN (V "d" >? 0) (
        CALL "close_level" [V "d"] ;;
        "d" ::= V "d" - 1 ;;
        ("$a" ::= G "g_cnt" + 8 * V "d" ;;
         ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "$v" ::= BV.add 64 (V "x") 1 ;;
        "$a" ::= G "g_cnt" + 8 * V "d" ;;
        ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
      "i" ::= V "i" + 1) (
      IF (V "t" ==? 0 &&? V "n" <=? V "i" + 1) (
        "go" ::= 0) (
        IF ((V "t" ==? 1 ||? V "t" ==? 2) &&? V "n" <=? V "i" + 8) (
          "go" ::= 0) (
          ("$a" ::= G "g_obj" + 4 * V "d" ;;
           ASSERT (G "g_obj$b" <=? G "g_obj" + 4 * V "d" &&? G "g_obj" + 4 * V "d" + 4 <=? G "g_obj$e") ;;
           "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHEN (V "o" !=? 0) (
            ("$v" ::= BV.bor 64 (BV.shl 64 1 8) 5 ;;
             "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
             ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            ("$v" ::= G "g_key" ;;
             "$a" ::= G "g_vals" + (16 * G "g_nv" + 8) ;;
             ASSERT (G "g_vals$b" <=? G "g_vals" + (16 * G "g_nv" + 8) &&? G "g_vals" + (16 * G "g_nv" + 8) + 8 <=? G "g_vals$e") ;;
             "mbase"⟦V "$a"⟧ ::= G "g_key$b" ;;
             "mend"⟦V "$a"⟧ ::= G "g_key$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
            G "g_nv" ::= BV.add 64 (G "g_nv") 1) ;;
          IF (V "t" ==? 0) (
            ("$a" ::= V "in" + (V "i" + 1) ;;
             ASSERT (V "in$b" <=? V "in" + (V "i" + 1) &&? V "in" + (V "i" + 1) + 1 <=? V "in$e") ;;
             "len" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (BV.sub 64 (BV.sub 64 (V "n") (V "i")) 2 <? V "len") (
              "len" ::= BV.sub 64 (BV.sub 64 (V "n") (V "i")) 2) ;;
            CALL "well_formed" [V "in" + (V "i" + 2), V "in$b", V "in$e", V "len"] ;;
            IF (G "ret_well_formed" !=? 0) (
              ("$v" ::= BV.bor 64 (BV.shl 64 (V "len") 8) 5 ;;
               "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
               ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              ("p" ::= V "in" + (V "i" + 2) ;;
               "p$b" ::= V "in$b" ;;
               "p$e" ::= V "in$e") ;;
              "$v" ::= V "p" ;;
              "$a" ::= G "g_vals" + (16 * G "g_nv" + 8) ;;
              ASSERT (G "g_vals$b" <=? G "g_vals" + (16 * G "g_nv" + 8) &&? G "g_vals" + (16 * G "g_nv" + 8) + 8 <=? G "g_vals$e") ;;
              "mbase"⟦V "$a"⟧ ::= V "p$b" ;;
              "mend"⟦V "$a"⟧ ::= V "p$e" ;;
              "mem"⟦V "$a"⟧ ::= V "$v" ;;
              "mem"⟦V "$a" + 1⟧ ::= 0 ;;
              "mem"⟦V "$a" + 2⟧ ::= 0 ;;
              "mem"⟦V "$a" + 3⟧ ::= 0 ;;
              "mem"⟦V "$a" + 4⟧ ::= 0 ;;
              "mem"⟦V "$a" + 5⟧ ::= 0 ;;
              "mem"⟦V "$a" + 6⟧ ::= 0 ;;
              "mem"⟦V "$a" + 7⟧ ::= 0 ;;
              SKIP) (
              "$v" ::= 2 ;;
              "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
              ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
            G "g_nv" ::= BV.add 64 (G "g_nv") 1 ;;
            "i" ::= V "i" + 2 + V "len" ;;
            ("$a" ::= G "g_cnt" + 8 * V "d" ;;
             ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
            "$v" ::= BV.add 64 (V "x") 1 ;;
            "$a" ::= G "g_cnt" + 8 * V "d" ;;
            ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
            "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
            "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
            "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
            SKIP) (
            IF (V "t" ==? 1 ||? V "t" ==? 2) (
              IF (V "t" ==? 2) (
                "$v" ::= 12 ;;
                "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
                ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) (
                "$v" ::= 4 ;;
                "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
                ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
              CALL "load_le" [V "in" + (V "i" + 1), V "in$b", V "in$e"] ;;
              ("$v" ::= G "ret_load_le" ;;
               "$a" ::= G "g_vals" + (16 * G "g_nv" + 8) ;;
               ASSERT (G "g_vals$b" <=? G "g_vals" + (16 * G "g_nv" + 8) &&? G "g_vals" + (16 * G "g_nv" + 8) + 8 <=? G "g_vals$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              G "g_nv" ::= BV.add 64 (G "g_nv") 1 ;;
              "i" ::= V "i" + 9 ;;
              ("$a" ::= G "g_cnt" + 8 * V "d" ;;
               ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
               "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              "$v" ::= BV.add 64 (V "x") 1 ;;
              "$a" ::= G "g_cnt" + 8 * V "d" ;;
              ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) (
              IF (V "t" ==? 6 &&? V "d" <? 4) (
                IF (BV.band 8 (V "b") 8 !=? 0) (
                  "$v" ::= 7 ;;
                  "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
                  ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) (
                  "$v" ::= 6 ;;
                  "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
                  ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) ;;
                "d" ::= V "d" + 1 ;;
                ("$v" ::= G "g_nv" ;;
                 "$a" ::= G "g_stk" + 8 * V "d" ;;
                 ASSERT (G "g_stk$b" <=? G "g_stk" + 8 * V "d" &&? G "g_stk" + 8 * V "d" + 8 <=? G "g_stk$e") ;;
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
                 "$a" ::= G "g_cnt" + 8 * V "d" ;;
                 ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                 "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                 "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                 "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                 "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                 "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                 SKIP) ;;
                IF (BV.band 8 (V "b") 8 !=? 0) (
                  "$v" ::= 1 ;;
                  "$a" ::= G "g_obj" + 4 * V "d" ;;
                  ASSERT (G "g_obj$b" <=? G "g_obj" + 4 * V "d" &&? G "g_obj" + 4 * V "d" + 4 <=? G "g_obj$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  SKIP) (
                  "$v" ::= 0 ;;
                  "$a" ::= G "g_obj" + 4 * V "d" ;;
                  ASSERT (G "g_obj$b" <=? G "g_obj" + 4 * V "d" &&? G "g_obj" + 4 * V "d" + 4 <=? G "g_obj$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  SKIP) ;;
                G "g_nv" ::= BV.add 64 (G "g_nv") 1 ;;
                "i" ::= V "i" + 1) (
                IF (V "t" ==? 3) (
                  "$v" ::= 11 ;;
                  "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
                  ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) (
                  IF (V "t" ==? 4) (
                    "$v" ::= 3 ;;
                    "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
                    ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) (
                    "$v" ::= 2 ;;
                    "$a" ::= G "g_vals" + 16 * G "g_nv" ;;
                    ASSERT (G "g_vals$b" <=? G "g_vals" + 16 * G "g_nv" &&? G "g_vals" + 16 * G "g_nv" + 8 <=? G "g_vals$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP)) ;;
                G "g_nv" ::= BV.add 64 (G "g_nv") 1 ;;
                "i" ::= V "i" + 1 ;;
                ("$a" ::= G "g_cnt" + 8 * V "d" ;;
                 ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
                 "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                "$v" ::= BV.add 64 (V "x") 1 ;;
                "$a" ::= G "g_cnt" + 8 * V "d" ;;
                ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP))))))) ;;
  WHILE (V "d" >? 0) (
    CALL "close_level" [V "d"] ;;
    "d" ::= V "d" - 1 ;;
    ("$a" ::= G "g_cnt" + 8 * V "d" ;;
     ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "$v" ::= BV.add 64 (V "x") 1 ;;
    "$a" ::= G "g_cnt" + 8 * V "d" ;;
    ASSERT (G "g_cnt$b" <=? G "g_cnt" + 8 * V "d" &&? G "g_cnt" + 8 * V "d" + 8 <=? G "g_cnt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  CALL "close_level" [0]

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

def dig8Body : Cmd :=
  ("q4h" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 109951163) 40) ;;
   "q4l" ::= BV.sub 32 (V "v") (BV.mul 32 (V "q4h") 10000) ;;
   "aa" ::= BV.lshr 32 (BV.mul 32 (V "q4h") 5243) 19 ;;
   "cc" ::= BV.lshr 32 (BV.mul 32 (V "q4l") 5243) 19 ;;
   "bb" ::= BV.sub 32 (V "q4h") (BV.mul 32 (V "aa") 100) ;;
   "dd" ::= BV.sub 32 (V "q4l") (BV.mul 32 (V "cc") 100)) ;;
  (("$a" ::= G "g_duo" + 2 * V "aa" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "aa" &&? G "g_duo" + 2 * V "aa" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  (("$a" ::= G "g_duo" + 2 * V "bb" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 2 ;;
   ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  (("$a" ::= G "g_duo" + 2 * V "cc" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 4 ;;
   ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  (("$a" ::= G "g_duo" + 2 * V "dd" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "dd" &&? G "g_duo" + 2 * V "dd" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 6 ;;
   ASSERT (V "buf$b" <=? V "buf" + 6 &&? V "buf" + 6 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("buf" ::= V "buf" + 8 ;;
   "buf$b" ::= V "buf$b" ;;
   "buf$e" ::= V "buf$e") ;;
  (G "ret_dig8" ::= V "buf" + 0 ;;
   G "ret_dig8$b" ::= V "buf$b" ;;
   G "ret_dig8$e" ::= V "buf$e") ;;
  RET

def dig4Body : Cmd :=
  "aa" ::= BV.lshr 32 (BV.mul 32 (V "v") 5243) 19 ;;
  "bb" ::= BV.sub 32 (V "v") (BV.mul 32 (V "aa") 100) ;;
  (("$a" ::= G "g_duo" + 2 * V "aa" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "aa" &&? G "g_duo" + 2 * V "aa" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  (("$a" ::= G "g_duo" + 2 * V "bb" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 2 ;;
   ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("buf" ::= V "buf" + 4 ;;
   "buf$b" ::= V "buf$b" ;;
   "buf$e" ::= V "buf$e") ;;
  (G "ret_dig4" ::= V "buf" + 0 ;;
   G "ret_dig4$b" ::= V "buf$b" ;;
   G "ret_dig4$e" ::= V "buf$e") ;;
  RET

def dig_upto8Body : Cmd :=
  IF (V "v" <? 100) (
    "lz" ::= 0 ;;
    WHEN (V "v" <? 10) ("lz" ::= 1) ;;
    ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "v") 2) (V "lz") ;;
     ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "v") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "v") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= V "y" ;;
     "$a" ::= V "buf" + 0 ;;
     ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("buf" ::= V "buf" + -V "lz" ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    ("buf" ::= V "buf" + 2 ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (G "ret_dig_upto8" ::= V "buf" + 0 ;;
     G "ret_dig_upto8$b" ::= V "buf$b" ;;
     G "ret_dig_upto8$e" ::= V "buf$e") ;;
    RET) (
    IF (V "v" <? 10000) (
      "aa" ::= BV.lshr 32 (BV.mul 32 (V "v") 5243) 19 ;;
      "bb" ::= BV.sub 32 (V "v") (BV.mul 32 (V "aa") 100) ;;
      (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
       ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
        ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       ("$v" ::= V "y" ;;
        "$a" ::= V "buf" + 0 ;;
        ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        SKIP) ;;
       "buf" ::= V "buf" + -V "lz" ;;
       "buf$b" ::= V "buf$b" ;;
       "buf$e" ::= V "buf$e") ;;
      (("$a" ::= G "g_duo" + 2 * V "bb" ;;
        ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       "$v" ::= V "y" ;;
       "$a" ::= V "buf" + 2 ;;
       ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("buf" ::= V "buf" + 4 ;;
       "buf$b" ::= V "buf$b" ;;
       "buf$e" ::= V "buf$e") ;;
      (G "ret_dig_upto8" ::= V "buf" + 0 ;;
       G "ret_dig_upto8$b" ::= V "buf$b" ;;
       G "ret_dig_upto8$e" ::= V "buf$e") ;;
      RET) (
      IF (V "v" <? 1000000) (
        ("aa" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 429497) 32) ;;
         "q4m" ::= BV.sub 32 (V "v") (BV.mul 32 (V "aa") 10000) ;;
         "bb" ::= BV.lshr 32 (BV.mul 32 (V "q4m") 5243) 19 ;;
         "cc" ::= BV.sub 32 (V "q4m") (BV.mul 32 (V "bb") 100)) ;;
        (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
         ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         ("$v" ::= V "y" ;;
          "$a" ::= V "buf" + 0 ;;
          ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          SKIP) ;;
         "buf" ::= V "buf" + -V "lz" ;;
         "buf$b" ::= V "buf$b" ;;
         "buf$e" ::= V "buf$e") ;;
        (("$a" ::= G "g_duo" + 2 * V "bb" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 2 ;;
         ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        (("$a" ::= G "g_duo" + 2 * V "cc" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 4 ;;
         ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("buf" ::= V "buf" + 6 ;;
         "buf$b" ::= V "buf$b" ;;
         "buf$e" ::= V "buf$e") ;;
        (G "ret_dig_upto8" ::= V "buf" + 0 ;;
         G "ret_dig_upto8$b" ::= V "buf$b" ;;
         G "ret_dig_upto8$e" ::= V "buf$e") ;;
        RET) (
        ("q4h" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 109951163) 40) ;;
         "q4l" ::= BV.sub 32 (V "v") (BV.mul 32 (V "q4h") 10000) ;;
         "aa" ::= BV.lshr 32 (BV.mul 32 (V "q4h") 5243) 19 ;;
         "cc" ::= BV.lshr 32 (BV.mul 32 (V "q4l") 5243) 19 ;;
         "bb" ::= BV.sub 32 (V "q4h") (BV.mul 32 (V "aa") 100) ;;
         "dd" ::= BV.sub 32 (V "q4l") (BV.mul 32 (V "cc") 100)) ;;
        (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
         ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         ("$v" ::= V "y" ;;
          "$a" ::= V "buf" + 0 ;;
          ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          SKIP) ;;
         "buf" ::= V "buf" + -V "lz" ;;
         "buf$b" ::= V "buf$b" ;;
         "buf$e" ::= V "buf$e") ;;
        (("$a" ::= G "g_duo" + 2 * V "bb" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 2 ;;
         ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        (("$a" ::= G "g_duo" + 2 * V "cc" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 4 ;;
         ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        (("$a" ::= G "g_duo" + 2 * V "dd" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "dd" &&? G "g_duo" + 2 * V "dd" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 6 ;;
         ASSERT (V "buf$b" <=? V "buf" + 6 &&? V "buf" + 6 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("buf" ::= V "buf" + 8 ;;
         "buf$b" ::= V "buf$b" ;;
         "buf$e" ::= V "buf$e") ;;
        (G "ret_dig_upto8" ::= V "buf" + 0 ;;
         G "ret_dig_upto8$b" ::= V "buf$b" ;;
         G "ret_dig_upto8$e" ::= V "buf$e") ;;
        RET)))

def dig5to8Body : Cmd :=
  IF (V "v" <? 1000000) (
    ("aa" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 429497) 32) ;;
     "q4m" ::= BV.sub 32 (V "v") (BV.mul 32 (V "aa") 10000) ;;
     "bb" ::= BV.lshr 32 (BV.mul 32 (V "q4m") 5243) 19 ;;
     "cc" ::= BV.sub 32 (V "q4m") (BV.mul 32 (V "bb") 100)) ;;
    (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
     ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("$v" ::= V "y" ;;
      "$a" ::= V "buf" + 0 ;;
      ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "buf" ::= V "buf" + -V "lz" ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (("$a" ::= G "g_duo" + 2 * V "bb" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 2 ;;
     ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    (("$a" ::= G "g_duo" + 2 * V "cc" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 4 ;;
     ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("buf" ::= V "buf" + 6 ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (G "ret_dig5to8" ::= V "buf" + 0 ;;
     G "ret_dig5to8$b" ::= V "buf$b" ;;
     G "ret_dig5to8$e" ::= V "buf$e") ;;
    RET) (
    ("q4h" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 109951163) 40) ;;
     "q4l" ::= BV.sub 32 (V "v") (BV.mul 32 (V "q4h") 10000) ;;
     "aa" ::= BV.lshr 32 (BV.mul 32 (V "q4h") 5243) 19 ;;
     "cc" ::= BV.lshr 32 (BV.mul 32 (V "q4l") 5243) 19 ;;
     "bb" ::= BV.sub 32 (V "q4h") (BV.mul 32 (V "aa") 100) ;;
     "dd" ::= BV.sub 32 (V "q4l") (BV.mul 32 (V "cc") 100)) ;;
    (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
     ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("$v" ::= V "y" ;;
      "$a" ::= V "buf" + 0 ;;
      ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "buf" ::= V "buf" + -V "lz" ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (("$a" ::= G "g_duo" + 2 * V "bb" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 2 ;;
     ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    (("$a" ::= G "g_duo" + 2 * V "cc" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 4 ;;
     ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    (("$a" ::= G "g_duo" + 2 * V "dd" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "dd" &&? G "g_duo" + 2 * V "dd" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 6 ;;
     ASSERT (V "buf$b" <=? V "buf" + 6 &&? V "buf" + 6 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("buf" ::= V "buf" + 8 ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (G "ret_dig5to8" ::= V "buf" + 0 ;;
     G "ret_dig5to8$b" ::= V "buf$b" ;;
     G "ret_dig5to8$e" ::= V "buf$e") ;;
    RET)

def put_u64Body : Cmd :=
  IF (V "v" <? 100000000) (
    CALL "dig_upto8" [BV.cast 32 (V "v"), V "buf" + 0, V "buf$b", V "buf$e"] ;;
    (G "ret_put_u64" ::= G "ret_dig_upto8" + 0 ;;
     G "ret_put_u64$b" ::= G "ret_dig_upto8$b" ;;
     G "ret_put_u64$e" ::= G "ret_dig_upto8$e") ;;
    RET) (
    IF (V "v" <? 10000000000000000) (
      "hgh" ::= BV.udiv 64 (V "v") 100000000 ;;
      "low" ::= BV.cast 32 (BV.sub 64 (V "v") (BV.mul 64 (V "hgh") 100000000)) ;;
      CALL "dig_upto8" [BV.cast 32 (V "hgh"), V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig_upto8" + 0 ;;
       "buf$b" ::= G "ret_dig_upto8$b" ;;
       "buf$e" ::= G "ret_dig_upto8$e") ;;
      CALL "dig8" [V "low", V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig8" + 0 ;;
       "buf$b" ::= G "ret_dig8$b" ;;
       "buf$e" ::= G "ret_dig8$e") ;;
      (G "ret_put_u64" ::= V "buf" + 0 ;;
       G "ret_put_u64$b" ::= V "buf$b" ;;
       G "ret_put_u64$e" ::= V "buf$e") ;;
      RET) (
      "t" ::= BV.udiv 64 (V "v") 100000000 ;;
      "low" ::= BV.cast 32 (BV.sub 64 (V "v") (BV.mul 64 (V "t") 100000000)) ;;
      "hgh" ::= BV.cast 32 (BV.udiv 64 (V "t") 10000) ;;
      "mid" ::= BV.cast 32 (BV.sub 64 (V "t") (BV.mul 64 (V "hgh") 10000)) ;;
      CALL "dig5to8" [BV.cast 32 (V "hgh"), V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig5to8" + 0 ;;
       "buf$b" ::= G "ret_dig5to8$b" ;;
       "buf$e" ::= G "ret_dig5to8$e") ;;
      CALL "dig4" [V "mid", V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig4" + 0 ;;
       "buf$b" ::= G "ret_dig4$b" ;;
       "buf$e" ::= G "ret_dig4$e") ;;
      CALL "dig8" [V "low", V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig8" + 0 ;;
       "buf$b" ::= G "ret_dig8$b" ;;
       "buf$e" ::= G "ret_dig8$e") ;;
      (G "ret_put_u64" ::= V "buf" + 0 ;;
       G "ret_put_u64$b" ::= V "buf$b" ;;
       G "ret_put_u64$e" ::= V "buf$e") ;;
      RET))

def put_numberBody : Cmd :=
  ("$a" ::= V "val" + 0 ;;
   ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  IF (BV.band 64 (V "t") 16 !=? 0) (
    STOP) (
    ("$a" ::= V "val" + 8 ;;
     ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
     "pos" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "neg" ::= BV.add 64 (BV.compl 64 (V "pos")) 1 ;;
    ("$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    IF (BV.band 64 (V "t") 8 !=? 0 &&? V "pos" >=? 9223372036854775808) (
      "sgn" ::= 1) (
      "sgn" ::= 0) ;;
    ("$v" ::= 45 ;;
     "$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    IF (V "sgn" !=? 0) (
      CALL "put_u64" [V "neg", V "cur" + V "sgn", V "cur$b", V "cur$e"]) (
      CALL "put_u64" [V "pos", V "cur" + V "sgn", V "cur$b", V "cur$e"]) ;;
    (G "ret_put_number" ::= G "ret_put_u64" + 0 ;;
     G "ret_put_number$b" ::= G "ret_put_u64$b" ;;
     G "ret_put_number$e" ::= G "ret_put_u64$e") ;;
    RET)

def put_nullBody : Cmd :=
  ("$v" ::= 11185913886062 ;;
   "$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("cur" ::= V "cur" + 4 ;;
   "cur$b" ::= V "cur$b" ;;
   "cur$e" ::= V "cur$e") ;;
  (G "ret_put_null" ::= V "cur" + 0 ;;
   G "ret_put_null$b" ::= V "cur$b" ;;
   G "ret_put_null$e" ::= V "cur$e") ;;
  RET

def put_boolBody : Cmd :=
  IF (V "b" !=? 0) (
    "$v" ::= 11185797034612 ;;
    "$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) (
    "$v" ::= 2863564006908262 ;;
    "$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  ("cur" ::= V "cur" + (5 - V "b") ;;
   "cur$b" ::= V "cur$b" ;;
   "cur$e" ::= V "cur$e") ;;
  (G "ret_put_bool" ::= V "cur" + 0 ;;
   G "ret_put_bool$b" ::= V "cur$b" ;;
   G "ret_put_bool$e" ::= V "cur$e") ;;
  RET

def write_oneBody : Cmd :=
  ("hdr" ::= 0 ;;
   "hdr$b" ::= 0 ;;
   "hdr$e" ::= 0) ;;
  CALL "esc_for" [V "flg"] ;;
  ("esct" ::= G "ret_esc_for" + 0 ;;
   "esct$b" ::= G "ret_esc_for$b" ;;
   "esct$e" ::= G "ret_esc_for$e") ;;
  ("$a" ::= V "val" + 0 ;;
   ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
   "ty" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "ty" ::= BV.band 64 (V "ty") 7 ;;
  "lbl" ::= 0 ;;
  IF (V "ty" ==? 5) (
    ("$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "len" ::= BV.lshr 64 (V "len") 8 ;;
    ("$a" ::= V "val" + 8 ;;
     ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
     "str" ::= A "mem" (V "$a") ;;
     "str$b" ::= A "mbase" (V "$a") ;;
     "str$e" ::= A "mend" (V "$a")) ;;
    (CALL "malloc" [BV.add 64 (BV.mul 64 (V "len") 6) 4] ;;
     ("hdr" ::= G "ret_malloc" + 0 ;;
      "hdr$b" ::= G "ret_malloc$b" ;;
      "hdr$e" ::= G "ret_malloc$e") ;;
     "cur" ::= V "hdr" + 0 ;;
     "cur$b" ::= V "hdr$b" ;;
     "cur$e" ::= V "hdr$e") ;;
    IF (V "hdr" ==? 0) (
      "lbl" ::= 2) (
      CALL "put_quoted" [V "cur" + 0, V "cur$b", V "cur$e", V "str" + 0, V "str$b", V "str$e", V "len", V "esct" + 0, V "esct$b", V "esct$e"] ;;
      "cur" ::= G "ret_put_quoted" + 0 ;;
      "cur$b" ::= G "ret_put_quoted$b" ;;
      "cur$e" ::= G "ret_put_quoted$e")) (
    IF (V "ty" ==? 4) (
      (CALL "malloc" [32] ;;
       ("hdr" ::= G "ret_malloc" + 0 ;;
        "hdr$b" ::= G "ret_malloc$b" ;;
        "hdr$e" ::= G "ret_malloc$e") ;;
       "cur" ::= V "hdr" + 0 ;;
       "cur$b" ::= V "hdr$b" ;;
       "cur$e" ::= V "hdr$e") ;;
      IF (V "hdr" ==? 0) (
        "lbl" ::= 2) (
        CALL "put_number" [V "cur" + 0, V "cur$b", V "cur$e", V "val" + 0, V "val$b", V "val$e", V "flg"] ;;
        ("cur" ::= G "ret_put_number" + 0 ;;
         "cur$b" ::= G "ret_put_number$b" ;;
         "cur$e" ::= G "ret_put_number$e") ;;
        WHEN (V "cur" ==? 0) ("lbl" ::= 4))) (
      IF (V "ty" ==? 3) (
        (CALL "malloc" [8] ;;
         ("hdr" ::= G "ret_malloc" + 0 ;;
          "hdr$b" ::= G "ret_malloc$b" ;;
          "hdr$e" ::= G "ret_malloc$e") ;;
         "cur" ::= V "hdr" + 0 ;;
         "cur$b" ::= V "hdr$b" ;;
         "cur$e" ::= V "hdr$e") ;;
        IF (V "hdr" ==? 0) (
          "lbl" ::= 2) (
          ("$a" ::= V "val" + 0 ;;
           ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "put_bool" [V "cur" + 0, V "cur$b", V "cur$e", BV.lshr 64 (BV.band 64 (V "x") 24) 3] ;;
          "cur" ::= G "ret_put_bool" + 0 ;;
          "cur$b" ::= G "ret_put_bool$b" ;;
          "cur$e" ::= G "ret_put_bool$e")) (
        IF (V "ty" ==? 2) (
          (CALL "malloc" [8] ;;
           ("hdr" ::= G "ret_malloc" + 0 ;;
            "hdr$b" ::= G "ret_malloc$b" ;;
            "hdr$e" ::= G "ret_malloc$e") ;;
           "cur" ::= V "hdr" + 0 ;;
           "cur$b" ::= V "hdr$b" ;;
           "cur$e" ::= V "hdr$e") ;;
          IF (V "hdr" ==? 0) (
            "lbl" ::= 2) (
            CALL "put_null" [V "cur" + 0, V "cur$b", V "cur$e"] ;;
            "cur" ::= G "ret_put_null" + 0 ;;
            "cur$b" ::= G "ret_put_null$b" ;;
            "cur$e" ::= G "ret_put_null$e")) (
          IF (V "ty" ==? 6) (
            (CALL "malloc" [4] ;;
             ("hdr" ::= G "ret_malloc" + 0 ;;
              "hdr$b" ::= G "ret_malloc$b" ;;
              "hdr$e" ::= G "ret_malloc$e") ;;
             "cur" ::= V "hdr" + 0 ;;
             "cur$b" ::= V "hdr$b" ;;
             "cur$e" ::= V "hdr$e") ;;
            IF (V "hdr" ==? 0) (
              "lbl" ::= 2) (
              ("$v" ::= 23899 ;;
               "$a" ::= V "cur" + 0 ;;
               ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               SKIP) ;;
              "cur" ::= V "cur" + 2 ;;
              "cur$b" ::= V "cur$b" ;;
              "cur$e" ::= V "cur$e")) (
            IF (V "ty" ==? 7) (
              (CALL "malloc" [4] ;;
               ("hdr" ::= G "ret_malloc" + 0 ;;
                "hdr$b" ::= G "ret_malloc$b" ;;
                "hdr$e" ::= G "ret_malloc$e") ;;
               "cur" ::= V "hdr" + 0 ;;
               "cur$b" ::= V "hdr$b" ;;
               "cur$e" ::= V "hdr$e") ;;
              IF (V "hdr" ==? 0) (
                "lbl" ::= 2) (
                ("$v" ::= 32123 ;;
                 "$a" ::= V "cur" + 0 ;;
                 ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 SKIP) ;;
                "cur" ::= V "cur" + 2 ;;
                "cur$b" ::= V "cur$b" ;;
                "cur$e" ::= V "cur$e")) (
              "lbl" ::= 3)))))) ;;
  IF (V "lbl" ==? 0) (
    ("$v" ::= 0 ;;
     "$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= V "cur" - V "hdr" ;;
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
    CALL "memset" [V "err" + 0, V "err$b", V "err$e", 0, 16] ;;
    (G "ret_write_one" ::= V "hdr" + 0 ;;
     G "ret_write_one$b" ::= V "hdr$b" ;;
     G "ret_write_one$e" ::= V "hdr$e") ;;
    RET) (
    IF (V "lbl" ==? 2) (
      WHEN (V "hdr" !=? 0) (CALL "free" [V "hdr" + 0, V "hdr$b", V "hdr$e"]) ;;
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
      ("$v" ::= 2 ;;
       "$a" ::= V "err" + 0 ;;
       ASSERT (V "err$b" <=? V "err" + 0 &&? V "err" + 0 + 4 <=? V "err$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      (("mp" ::= G "g_wmsgs" + 1 ;;
        "mp$b" ::= G "g_wmsgs$b" ;;
        "mp$e" ::= G "g_wmsgs$e") ;;
       "$v" ::= V "mp" ;;
       "$a" ::= V "err" + 8 ;;
       ASSERT (V "err$b" <=? V "err" + 8 &&? V "err" + 8 + 8 <=? V "err$e") ;;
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
      SKIP ;;
      ("t" ::= 0 ;;
       "t$b" ::= 0 ;;
       "t$e" ::= 0) ;;
      (G "ret_write_one" ::= V "t" + 0 ;;
       G "ret_write_one$b" ::= V "t$b" ;;
       G "ret_write_one$e" ::= V "t$e") ;;
      RET) (
      IF (V "lbl" ==? 3) (
        WHEN (V "hdr" !=? 0) (CALL "free" [V "hdr" + 0, V "hdr$b", V "hdr$e"]) ;;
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
        ("$v" ::= 3 ;;
         "$a" ::= V "err" + 0 ;;
         ASSERT (V "err$b" <=? V "err" + 0 &&? V "err" + 0 + 4 <=? V "err$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        (("mp" ::= G "g_wmsgs" + 2 ;;
          "mp$b" ::= G "g_wmsgs$b" ;;
          "mp$e" ::= G "g_wmsgs$e") ;;
         "$v" ::= V "mp" ;;
         "$a" ::= V "err" + 8 ;;
         ASSERT (V "err$b" <=? V "err" + 8 &&? V "err" + 8 + 8 <=? V "err$e") ;;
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
        SKIP ;;
        ("t" ::= 0 ;;
         "t$b" ::= 0 ;;
         "t$e" ::= 0) ;;
        (G "ret_write_one" ::= V "t" + 0 ;;
         G "ret_write_one$b" ::= V "t$b" ;;
         G "ret_write_one$e" ::= V "t$e") ;;
        RET) (
        WHEN (V "hdr" !=? 0) (CALL "free" [V "hdr" + 0, V "hdr$b", V "hdr$e"]) ;;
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
        ("$v" ::= 4 ;;
         "$a" ::= V "err" + 0 ;;
         ASSERT (V "err$b" <=? V "err" + 0 &&? V "err" + 0 + 4 <=? V "err$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        (("mp" ::= G "g_wmsgs" + 3 ;;
          "mp$b" ::= G "g_wmsgs$b" ;;
          "mp$e" ::= G "g_wmsgs$e") ;;
         "$v" ::= V "mp" ;;
         "$a" ::= V "err" + 8 ;;
         ASSERT (V "err$b" <=? V "err" + 8 &&? V "err" + 8 + 8 <=? V "err$e") ;;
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
        SKIP ;;
        ("t" ::= 0 ;;
         "t$b" ::= 0 ;;
         "t$e" ::= 0) ;;
        (G "ret_write_one" ::= V "t" + 0 ;;
         G "ret_write_one$b" ::= V "t$b" ;;
         G "ret_write_one$e" ::= V "t$e") ;;
        RET)))

def ceil_toBody : Cmd :=
  IF (BV.band 64 (V "unit") (BV.sub 64 (V "unit") 1) ==? 0) (
    G "ret_ceil_to" ::= BV.band 64 (BV.add 64 (V "size") (BV.sub 64 (V "unit") 1)) (BV.compl 64 (BV.sub 64 (V "unit") 1)) ;;
    RET) (
    G "ret_ceil_to" ::= BV.sub 64 (BV.sub 64 (BV.add 64 (V "size") (V "unit")) (BV.urem 64 (BV.sub 64 (BV.add 64 (V "size") (V "unit")) 1) (V "unit"))) 1 ;;
    RET)

def write_doc_flatBody : Cmd :=
  CALL "esc_for" [V "flg"] ;;
  ("esct" ::= G "ret_esc_for" + 0 ;;
   "esct$b" ::= G "ret_esc_for$b" ;;
   "esct$e" ::= G "ret_esc_for$e") ;;
  ("$a" ::= V "doc" + 48 ;;
   ASSERT (V "doc$b" <=? V "doc" + 48 &&? V "doc" + 48 + 8 <=? V "doc$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "alen" ::= BV.add 64 (BV.mul 64 (V "x") 18) 64 ;;
  CALL "ceil_to" [V "alen", 8] ;;
  "alen" ::= G "ret_ceil_to" ;;
  CALL "malloc" [V "alen"] ;;
  ("hdr" ::= G "ret_malloc" + 0 ;;
   "hdr$b" ::= G "ret_malloc$b" ;;
   "hdr$e" ::= G "ret_malloc$e") ;;
  "lbl" ::= 0 ;;
  IF (V "hdr" ==? 0) (
    "lbl" ::= 2) (
    ("cur" ::= V "hdr" + 0 ;;
     "cur$b" ::= V "hdr$b" ;;
     "cur$e" ::= V "hdr$e") ;;
    ("end" ::= V "hdr" + V "alen" ;;
     "end$b" ::= V "hdr$b" ;;
     "end$e" ::= V "hdr$e") ;;
    ("ctx" ::= V "end" + 0 ;;
     "ctx$b" ::= V "end$b" ;;
     "ctx$e" ::= V "end$e") ;;
    ("$a" ::= V "doc" + 0 ;;
     ASSERT (V "doc$b" <=? V "doc" + 0 &&? V "doc" + 0 + 8 <=? V "doc$e") ;;
     "val" ::= A "mem" (V "$a") ;;
     "val$b" ::= A "mbase" (V "$a") ;;
     "val$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "ty" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "ty" ::= BV.band 64 (V "ty") 7 ;;
    IF (V "ty" ==? 7) ("obj" ::= 1) ("obj" ::= 0) ;;
    ("$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "clen2" ::= BV.shl 64 (BV.lshr 64 (V "x") 8) (V "obj") ;;
    (("$v" ::= BV.bor 8 91 (BV.shl 8 (V "obj") 5) ;;
      "$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "cur" ::= V "cur" + 1 ;;
     "cur$b" ::= V "cur$b" ;;
     "cur$e" ::= V "cur$e") ;;
    ("val" ::= V "val" + 16 ;;
     "val$b" ::= V "val$b" ;;
     "val$e" ::= V "val$e") ;;
    "st" ::= 1 ;;
    WHILE (V "st" !=? 0 &&? V "lbl" ==? 0) (
      IF (V "st" ==? 1) (
        ("$a" ::= V "val" + 0 ;;
         ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
         "ty" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "ty" ::= BV.band 64 (V "ty") 7 ;;
        "next" ::= 1 ;;
        IF (V "ty" ==? 5) (
          "key" ::= BV.band 8 (V "obj") (BV.compl 8 (BV.cast 8 (V "clen2"))) ;;
          ("$a" ::= V "val" + 0 ;;
           ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
           "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          "len" ::= BV.lshr 64 (V "len") 8 ;;
          ("$a" ::= V "val" + 8 ;;
           ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
           "str" ::= A "mem" (V "$a") ;;
           "str$b" ::= A "mbase" (V "$a") ;;
           "str$e" ::= A "mend" (V "$a")) ;;
          ("ext" ::= BV.add 64 (BV.mul 64 (V "len") 6) 16 ;;
           WHEN (V "lbl" ==? 0 &&? V "ctx" <=? V "cur" + V "ext") (
             IF (V "ext" <? BV.udiv 64 (V "alen") 2) (
               "inc" ::= BV.udiv 64 (V "alen") 2) (
               "inc" ::= V "ext") ;;
             CALL "ceil_to" [V "inc", 8] ;;
             "inc" ::= G "ret_ceil_to" ;;
             IF (BV.add 64 (V "alen") (V "inc") <? V "alen" ||? BV.add 64 (V "alen") (V "inc") <? V "inc") (
               "lbl" ::= 2) (
               "alen" ::= BV.add 64 (V "alen") (V "inc") ;;
               CALL "realloc" [V "hdr" + 0, V "hdr$b", V "hdr$e", V "alen"] ;;
               ("tmp" ::= G "ret_realloc" + 0 ;;
                "tmp$b" ::= G "ret_realloc$b" ;;
                "tmp$e" ::= G "ret_realloc$e") ;;
               IF (V "tmp" ==? 0) (
                 "lbl" ::= 2) (
                 "clen" ::= V "end" - V "ctx" ;;
                 ("ctmp" ::= V "tmp" + BV.sub 64 (V "alen") (V "clen") ;;
                  "ctmp$b" ::= V "tmp$b" ;;
                  "ctmp$e" ::= V "tmp$e") ;;
                 CALL "memmove" [V "ctmp" + 0, V "ctmp$b", V "ctmp$e", V "tmp" + (V "ctx" - V "hdr"), V "tmp$b", V "tmp$e", V "clen"] ;;
                 ("ctx" ::= V "ctmp" + 0 ;;
                  "ctx$b" ::= V "ctmp$b" ;;
                  "ctx$e" ::= V "ctmp$e") ;;
                 ("cur" ::= V "tmp" + (V "cur" - V "hdr") ;;
                  "cur$b" ::= V "tmp$b" ;;
                  "cur$e" ::= V "tmp$e") ;;
                 ("end" ::= V "tmp" + V "alen" ;;
                  "end$b" ::= V "tmp$b" ;;
                  "end$e" ::= V "tmp$e") ;;
                 "hdr" ::= V "tmp" + 0 ;;
                 "hdr$b" ::= V "tmp$b" ;;
                 "hdr$e" ::= V "tmp$e")))) ;;
          WHEN (V "lbl" ==? 0) (
            CALL "put_quoted" [V "cur" + 0, V "cur$b", V "cur$e", V "str" + 0, V "str$b", V "str$e", V "len", V "esct" + 0, V "esct$b", V "esct$e"] ;;
            ("cur" ::= G "ret_put_quoted" + 0 ;;
             "cur$b" ::= G "ret_put_quoted$b" ;;
             "cur$e" ::= G "ret_put_quoted$e") ;;
            IF (BV.band 8 (V "key") 1 !=? 0) (
              ("$v" ::= 58 ;;
               "$a" ::= V "cur" + 0 ;;
               ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "cur" ::= V "cur" + 1 ;;
              "cur$b" ::= V "cur$b" ;;
              "cur$e" ::= V "cur$e") (
              ("$v" ::= 44 ;;
               "$a" ::= V "cur" + 0 ;;
               ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "cur" ::= V "cur" + 1 ;;
              "cur$b" ::= V "cur$b" ;;
              "cur$e" ::= V "cur$e"))) (
          IF (V "ty" ==? 4) (
            ("ext" ::= 32 ;;
             WHEN (V "lbl" ==? 0 &&? V "ctx" <=? V "cur" + V "ext") (
               IF (V "ext" <? BV.udiv 64 (V "alen") 2) (
                 "inc" ::= BV.udiv 64 (V "alen") 2) (
                 "inc" ::= V "ext") ;;
               CALL "ceil_to" [V "inc", 8] ;;
               "inc" ::= G "ret_ceil_to" ;;
               IF (BV.add 64 (V "alen") (V "inc") <? V "alen" ||? BV.add 64 (V "alen") (V "inc") <? V "inc") (
                 "lbl" ::= 2) (
                 "alen" ::= BV.add 64 (V "alen") (V "inc") ;;
                 CALL "realloc" [V "hdr" + 0, V "hdr$b", V "hdr$e", V "alen"] ;;
                 ("tmp" ::= G "ret_realloc" + 0 ;;
                  "tmp$b" ::= G "ret_realloc$b" ;;
                  "tmp$e" ::= G "ret_realloc$e") ;;
                 IF (V "tmp" ==? 0) (
                   "lbl" ::= 2) (
                   "clen" ::= V "end" - V "ctx" ;;
                   ("ctmp" ::= V "tmp" + BV.sub 64 (V "alen") (V "clen") ;;
                    "ctmp$b" ::= V "tmp$b" ;;
                    "ctmp$e" ::= V "tmp$e") ;;
                   CALL "memmove" [V "ctmp" + 0, V "ctmp$b", V "ctmp$e", V "tmp" + (V "ctx" - V "hdr"), V "tmp$b", V "tmp$e", V "clen"] ;;
                   ("ctx" ::= V "ctmp" + 0 ;;
                    "ctx$b" ::= V "ctmp$b" ;;
                    "ctx$e" ::= V "ctmp$e") ;;
                   ("cur" ::= V "tmp" + (V "cur" - V "hdr") ;;
                    "cur$b" ::= V "tmp$b" ;;
                    "cur$e" ::= V "tmp$e") ;;
                   ("end" ::= V "tmp" + V "alen" ;;
                    "end$b" ::= V "tmp$b" ;;
                    "end$e" ::= V "tmp$e") ;;
                   "hdr" ::= V "tmp" + 0 ;;
                   "hdr$b" ::= V "tmp$b" ;;
                   "hdr$e" ::= V "tmp$e")))) ;;
            WHEN (V "lbl" ==? 0) (
              CALL "put_number" [V "cur" + 0, V "cur$b", V "cur$e", V "val" + 0, V "val$b", V "val$e", V "flg"] ;;
              ("cur" ::= G "ret_put_number" + 0 ;;
               "cur$b" ::= G "ret_put_number$b" ;;
               "cur$e" ::= G "ret_put_number$e") ;;
              IF (V "cur" ==? 0) (
                "lbl" ::= 4) (
                ("$v" ::= 44 ;;
                 "$a" ::= V "cur" + 0 ;;
                 ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) ;;
                "cur" ::= V "cur" + 1 ;;
                "cur$b" ::= V "cur$b" ;;
                "cur$e" ::= V "cur$e"))) (
            IF (V "ty" ==? 3) (
              ("ext" ::= 16 ;;
               WHEN (V "lbl" ==? 0 &&? V "ctx" <=? V "cur" + V "ext") (
                 IF (V "ext" <? BV.udiv 64 (V "alen") 2) (
                   "inc" ::= BV.udiv 64 (V "alen") 2) (
                   "inc" ::= V "ext") ;;
                 CALL "ceil_to" [V "inc", 8] ;;
                 "inc" ::= G "ret_ceil_to" ;;
                 IF (BV.add 64 (V "alen") (V "inc") <? V "alen" ||? BV.add 64 (V "alen") (V "inc") <? V "inc") (
                   "lbl" ::= 2) (
                   "alen" ::= BV.add 64 (V "alen") (V "inc") ;;
                   CALL "realloc" [V "hdr" + 0, V "hdr$b", V "hdr$e", V "alen"] ;;
                   ("tmp" ::= G "ret_realloc" + 0 ;;
                    "tmp$b" ::= G "ret_realloc$b" ;;
                    "tmp$e" ::= G "ret_realloc$e") ;;
                   IF (V "tmp" ==? 0) (
                     "lbl" ::= 2) (
                     "clen" ::= V "end" - V "ctx" ;;
                     ("ctmp" ::= V "tmp" + BV.sub 64 (V "alen") (V "clen") ;;
                      "ctmp$b" ::= V "tmp$b" ;;
                      "ctmp$e" ::= V "tmp$e") ;;
                     CALL "memmove" [V "ctmp" + 0, V "ctmp$b", V "ctmp$e", V "tmp" + (V "ctx" - V "hdr"), V "tmp$b", V "tmp$e", V "clen"] ;;
                     ("ctx" ::= V "ctmp" + 0 ;;
                      "ctx$b" ::= V "ctmp$b" ;;
                      "ctx$e" ::= V "ctmp$e") ;;
                     ("cur" ::= V "tmp" + (V "cur" - V "hdr") ;;
                      "cur$b" ::= V "tmp$b" ;;
                      "cur$e" ::= V "tmp$e") ;;
                     ("end" ::= V "tmp" + V "alen" ;;
                      "end$b" ::= V "tmp$b" ;;
                      "end$e" ::= V "tmp$e") ;;
                     "hdr" ::= V "tmp" + 0 ;;
                     "hdr$b" ::= V "tmp$b" ;;
                     "hdr$e" ::= V "tmp$e")))) ;;
              WHEN (V "lbl" ==? 0) (
                ("$a" ::= V "val" + 0 ;;
                 ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
                 "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                CALL "put_bool" [V "cur" + 0, V "cur$b", V "cur$e", BV.lshr 64 (BV.band 64 (V "x") 24) 3] ;;
                ("cur" ::= G "ret_put_bool" + 0 ;;
                 "cur$b" ::= G "ret_put_bool$b" ;;
                 "cur$e" ::= G "ret_put_bool$e") ;;
                "cur" ::= V "cur" + 1 ;;
                "cur$b" ::= V "cur$b" ;;
                "cur$e" ::= V "cur$e")) (
              IF (V "ty" ==? 2) (
                ("ext" ::= 16 ;;
                 WHEN (V "lbl" ==? 0 &&? V "ctx" <=? V "cur" + V "ext") (
                   IF (V "ext" <? BV.udiv 64 (V "alen") 2) (
                     "inc" ::= BV.udiv 64 (V "alen") 2) (
                     "inc" ::= V "ext") ;;
                   CALL "ceil_to" [V "inc", 8] ;;
                   "inc" ::= G "ret_ceil_to" ;;
                   IF (BV.add 64 (V "alen") (V "inc") <? V "alen" ||? BV.add 64 (V "alen") (V "inc") <? V "inc") (
                     "lbl" ::= 2) (
                     "alen" ::= BV.add 64 (V "alen") (V "inc") ;;
                     CALL "realloc" [V "hdr" + 0, V "hdr$b", V "hdr$e", V "alen"] ;;
                     ("tmp" ::= G "ret_realloc" + 0 ;;
                      "tmp$b" ::= G "ret_realloc$b" ;;
                      "tmp$e" ::= G "ret_realloc$e") ;;
                     IF (V "tmp" ==? 0) (
                       "lbl" ::= 2) (
                       "clen" ::= V "end" - V "ctx" ;;
                       ("ctmp" ::= V "tmp" + BV.sub 64 (V "alen") (V "clen") ;;
                        "ctmp$b" ::= V "tmp$b" ;;
                        "ctmp$e" ::= V "tmp$e") ;;
                       CALL "memmove" [V "ctmp" + 0, V "ctmp$b", V "ctmp$e", V "tmp" + (V "ctx" - V "hdr"), V "tmp$b", V "tmp$e", V "clen"] ;;
                       ("ctx" ::= V "ctmp" + 0 ;;
                        "ctx$b" ::= V "ctmp$b" ;;
                        "ctx$e" ::= V "ctmp$e") ;;
                       ("cur" ::= V "tmp" + (V "cur" - V "hdr") ;;
                        "cur$b" ::= V "tmp$b" ;;
                        "cur$e" ::= V "tmp$e") ;;
                       ("end" ::= V "tmp" + V "alen" ;;
                        "end$b" ::= V "tmp$b" ;;
                        "end$e" ::= V "tmp$e") ;;
                       "hdr" ::= V "tmp" + 0 ;;
                       "hdr$b" ::= V "tmp$b" ;;
                       "hdr$e" ::= V "tmp$e")))) ;;
                WHEN (V "lbl" ==? 0) (
                  CALL "put_null" [V "cur" + 0, V "cur$b", V "cur$e"] ;;
                  ("cur" ::= G "ret_put_null" + 0 ;;
                   "cur$b" ::= G "ret_put_null$b" ;;
                   "cur$e" ::= G "ret_put_null$e") ;;
                  "cur" ::= V "cur" + 1 ;;
                  "cur$b" ::= V "cur$b" ;;
                  "cur$e" ::= V "cur$e")) (
                IF (V "ty" ==? 6 ||? V "ty" ==? 7) (
                  ("$a" ::= V "val" + 0 ;;
                   ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
                   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                  "clen3" ::= BV.lshr 64 (V "x") 8 ;;
                  IF (V "ty" ==? 7) ("obj3" ::= 1) ("obj3" ::= 0) ;;
                  ("ext" ::= 16 ;;
                   WHEN (V "lbl" ==? 0 &&? V "ctx" <=? V "cur" + V "ext") (
                     IF (V "ext" <? BV.udiv 64 (V "alen") 2) (
                       "inc" ::= BV.udiv 64 (V "alen") 2) (
                       "inc" ::= V "ext") ;;
                     CALL "ceil_to" [V "inc", 8] ;;
                     "inc" ::= G "ret_ceil_to" ;;
                     IF (BV.add 64 (V "alen") (V "inc") <? V "alen" ||? BV.add 64 (V "alen") (V "inc") <? V "inc") (
                       "lbl" ::= 2) (
                       "alen" ::= BV.add 64 (V "alen") (V "inc") ;;
                       CALL "realloc" [V "hdr" + 0, V "hdr$b", V "hdr$e", V "alen"] ;;
                       ("tmp" ::= G "ret_realloc" + 0 ;;
                        "tmp$b" ::= G "ret_realloc$b" ;;
                        "tmp$e" ::= G "ret_realloc$e") ;;
                       IF (V "tmp" ==? 0) (
                         "lbl" ::= 2) (
                         "clen" ::= V "end" - V "ctx" ;;
                         ("ctmp" ::= V "tmp" + BV.sub 64 (V "alen") (V "clen") ;;
                          "ctmp$b" ::= V "tmp$b" ;;
                          "ctmp$e" ::= V "tmp$e") ;;
                         CALL "memmove" [V "ctmp" + 0, V "ctmp$b", V "ctmp$e", V "tmp" + (V "ctx" - V "hdr"), V "tmp$b", V "tmp$e", V "clen"] ;;
                         ("ctx" ::= V "ctmp" + 0 ;;
                          "ctx$b" ::= V "ctmp$b" ;;
                          "ctx$e" ::= V "ctmp$e") ;;
                         ("cur" ::= V "tmp" + (V "cur" - V "hdr") ;;
                          "cur$b" ::= V "tmp$b" ;;
                          "cur$e" ::= V "tmp$e") ;;
                         ("end" ::= V "tmp" + V "alen" ;;
                          "end$b" ::= V "tmp$b" ;;
                          "end$e" ::= V "tmp$e") ;;
                         "hdr" ::= V "tmp" + 0 ;;
                         "hdr$b" ::= V "tmp$b" ;;
                         "hdr$e" ::= V "tmp$e")))) ;;
                  WHEN (V "lbl" ==? 0) (
                    IF (V "clen3" ==? 0) (
                      (("$v" ::= BV.bor 8 91 (BV.shl 8 (V "obj3") 5) ;;
                        "$a" ::= V "cur" + 0 ;;
                        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                        SKIP) ;;
                       "cur" ::= V "cur" + 1 ;;
                       "cur$b" ::= V "cur$b" ;;
                       "cur$e" ::= V "cur$e") ;;
                      (("$v" ::= BV.bor 8 93 (BV.shl 8 (V "obj3") 5) ;;
                        "$a" ::= V "cur" + 0 ;;
                        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                        SKIP) ;;
                       "cur" ::= V "cur" + 1 ;;
                       "cur$b" ::= V "cur$b" ;;
                       "cur$e" ::= V "cur$e") ;;
                      ("$v" ::= 44 ;;
                       "$a" ::= V "cur" + 0 ;;
                       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       SKIP) ;;
                      "cur" ::= V "cur" + 1 ;;
                      "cur$b" ::= V "cur$b" ;;
                      "cur$e" ::= V "cur$e") (
                      ("ctx" ::= V "ctx" + -8 ;;
                       "ctx$b" ::= V "ctx$b" ;;
                       "ctx$e" ::= V "ctx$e") ;;
                      ("$v" ::= BV.bor 64 (BV.shl 64 (V "clen2") 1) (V "obj") ;;
                       "$a" ::= V "ctx" + 0 ;;
                       ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 8 <=? V "ctx$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                       SKIP) ;;
                      "clen2" ::= BV.shl 64 (V "clen3") (V "obj3") ;;
                      "obj" ::= V "obj3" ;;
                      (("$v" ::= BV.bor 8 91 (BV.shl 8 (V "obj") 5) ;;
                        "$a" ::= V "cur" + 0 ;;
                        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                        SKIP) ;;
                       "cur" ::= V "cur" + 1 ;;
                       "cur$b" ::= V "cur$b" ;;
                       "cur$e" ::= V "cur$e") ;;
                      ("val" ::= V "val" + 16 ;;
                       "val$b" ::= V "val$b" ;;
                       "val$e" ::= V "val$e") ;;
                      "next" ::= 0))) (
                  "lbl" ::= 3))))) ;;
        WHEN (V "lbl" ==? 0 &&? V "next" ==? 1) (
          ("val" ::= V "val" + 16 ;;
           "val$b" ::= V "val$b" ;;
           "val$e" ::= V "val$e") ;;
          "clen2" ::= BV.sub 64 (V "clen2") 1 ;;
          WHEN (V "clen2" ==? 0) ("st" ::= 2))) (
        ("cur" ::= V "cur" + -1 ;;
         "cur$b" ::= V "cur$b" ;;
         "cur$e" ::= V "cur$e") ;;
        (("$v" ::= BV.bor 8 93 (BV.shl 8 (V "obj") 5) ;;
          "$a" ::= V "cur" + 0 ;;
          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "cur" ::= V "cur" + 1 ;;
         "cur$b" ::= V "cur$b" ;;
         "cur$e" ::= V "cur$e") ;;
        (("$v" ::= 44 ;;
          "$a" ::= V "cur" + 0 ;;
          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "cur" ::= V "cur" + 1 ;;
         "cur$b" ::= V "cur$b" ;;
         "cur$e" ::= V "cur$e") ;;
        IF (V "end" <=? V "ctx") (
          "st" ::= 0) (
          ("$a" ::= V "ctx" + 0 ;;
           ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 8 <=? V "ctx$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          "clen2" ::= BV.lshr 64 (V "x") 1 ;;
          "obj" ::= BV.band 64 (V "x") 1 ;;
          ("ctx" ::= V "ctx" + 8 ;;
           "ctx$b" ::= V "ctx$b" ;;
           "ctx$e" ::= V "ctx$e") ;;
          "clen2" ::= BV.sub 64 (V "clen2") 1 ;;
          IF (V "clen2" >? 0) ("st" ::= 1) ("st" ::= 2))))) ;;
  IF (V "lbl" ==? 0) (
    ("cur" ::= V "cur" + -1 ;;
     "cur$b" ::= V "cur$b" ;;
     "cur$e" ::= V "cur$e") ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= V "cur" - V "hdr" ;;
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
    CALL "memset" [V "err" + 0, V "err$b", V "err$e", 0, 16] ;;
    (G "ret_write_doc_flat" ::= V "hdr" + 0 ;;
     G "ret_write_doc_flat$b" ::= V "hdr$b" ;;
     G "ret_write_doc_flat$e" ::= V "hdr$e") ;;
    RET) (
    IF (V "lbl" ==? 2) (
      SKIP ;;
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
      ("$v" ::= 2 ;;
       "$a" ::= V "err" + 0 ;;
       ASSERT (V "err$b" <=? V "err" + 0 &&? V "err" + 0 + 4 <=? V "err$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      (("mp" ::= G "g_wmsgs" + 1 ;;
        "mp$b" ::= G "g_wmsgs$b" ;;
        "mp$e" ::= G "g_wmsgs$e") ;;
       "$v" ::= V "mp" ;;
       "$a" ::= V "err" + 8 ;;
       ASSERT (V "err$b" <=? V "err" + 8 &&? V "err" + 8 + 8 <=? V "err$e") ;;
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
      WHEN (V "hdr" !=? 0) (CALL "free" [V "hdr" + 0, V "hdr$b", V "hdr$e"]) ;;
      ("t" ::= 0 ;;
       "t$b" ::= 0 ;;
       "t$e" ::= 0) ;;
      (G "ret_write_doc_flat" ::= V "t" + 0 ;;
       G "ret_write_doc_flat$b" ::= V "t$b" ;;
       G "ret_write_doc_flat$e" ::= V "t$e") ;;
      RET) (
      IF (V "lbl" ==? 3) (
        SKIP ;;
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
        ("$v" ::= 3 ;;
         "$a" ::= V "err" + 0 ;;
         ASSERT (V "err$b" <=? V "err" + 0 &&? V "err" + 0 + 4 <=? V "err$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        (("mp" ::= G "g_wmsgs" + 2 ;;
          "mp$b" ::= G "g_wmsgs$b" ;;
          "mp$e" ::= G "g_wmsgs$e") ;;
         "$v" ::= V "mp" ;;
         "$a" ::= V "err" + 8 ;;
         ASSERT (V "err$b" <=? V "err" + 8 &&? V "err" + 8 + 8 <=? V "err$e") ;;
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
        WHEN (V "hdr" !=? 0) (CALL "free" [V "hdr" + 0, V "hdr$b", V "hdr$e"]) ;;
        ("t" ::= 0 ;;
         "t$b" ::= 0 ;;
         "t$e" ::= 0) ;;
        (G "ret_write_doc_flat" ::= V "t" + 0 ;;
         G "ret_write_doc_flat$b" ::= V "t$b" ;;
         G "ret_write_doc_flat$e" ::= V "t$e") ;;
        RET) (
        SKIP ;;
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
        ("$v" ::= 4 ;;
         "$a" ::= V "err" + 0 ;;
         ASSERT (V "err$b" <=? V "err" + 0 &&? V "err" + 0 + 4 <=? V "err$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        (("mp" ::= G "g_wmsgs" + 3 ;;
          "mp$b" ::= G "g_wmsgs$b" ;;
          "mp$e" ::= G "g_wmsgs$e") ;;
         "$v" ::= V "mp" ;;
         "$a" ::= V "err" + 8 ;;
         ASSERT (V "err$b" <=? V "err" + 8 &&? V "err" + 8 + 8 <=? V "err$e") ;;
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
        WHEN (V "hdr" !=? 0) (CALL "free" [V "hdr" + 0, V "hdr$b", V "hdr$e"]) ;;
        ("t" ::= 0 ;;
         "t$b" ::= 0 ;;
         "t$e" ::= 0) ;;
        (G "ret_write_doc_flat" ::= V "t" + 0 ;;
         G "ret_write_doc_flat$b" ::= V "t$b" ;;
         G "ret_write_doc_flat$e" ::= V "t$e") ;;
        RET)))

def write_anyBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [16] ;;
   ("derr" ::= G "ret_alloca" + 0 ;;
    "derr$b" ::= G "ret_alloca$b" ;;
    "derr$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [8] ;;
   ("dlen" ::= G "ret_alloca" + 0 ;;
    "dlen$b" ::= G "ret_alloca$b" ;;
    "dlen$e" ::= G "ret_alloca$e") ;;
   WHEN (V "err" ==? 0) (
     "err" ::= V "derr" + 0 ;;
     "err$b" ::= V "derr$b" ;;
     "err$e" ::= V "derr$e") ;;
   WHEN (V "lenp" ==? 0) (
     "lenp" ::= V "dlen" + 0 ;;
     "lenp$b" ::= V "dlen$b" ;;
     "lenp$e" ::= V "dlen$e") ;;
   IF (V "alcp" !=? 0) (
     "$a" ::= V "alcp" + 0 ;;
     ASSERT (V "alcp$b" <=? V "alcp" + 0 &&? V "alcp" + 0 + 8 <=? V "alcp$e") ;;
     "alc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) (
     "alc" ::= 1) ;;
   WHEN (V "doc" ==? 0) (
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
     ("t" ::= G "g_wmsgs" + 0 ;;
      "t$b" ::= G "g_wmsgs$b" ;;
      "t$e" ::= G "g_wmsgs$e") ;;
     ("$v" ::= V "t" ;;
      "$a" ::= V "err" + 8 ;;
      ASSERT (V "err$b" <=? V "err" + 8 &&? V "err" + 8 + 8 <=? V "err$e") ;;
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
     ("$v" ::= 1 ;;
      "$a" ::= V "err" + 0 ;;
      ASSERT (V "err$b" <=? V "err" + 0 &&? V "err" + 0 + 4 <=? V "err$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("t" ::= 0 ;;
      "t$b" ::= 0 ;;
      "t$e" ::= 0) ;;
     (G "ret_write_any" ::= V "t" + 0 ;;
      G "ret_write_any$b" ::= V "t$b" ;;
      G "ret_write_any$e" ::= V "t$e") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "doc" + 48 ;;
    ASSERT (V "doc$b" <=? V "doc" + 48 &&? V "doc" + 48 + 8 <=? V "doc$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "x" ==? 1) (
     ("$a" ::= V "doc" + 0 ;;
      ASSERT (V "doc$b" <=? V "doc" + 0 &&? V "doc" + 0 + 8 <=? V "doc$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     CALL "write_one" [V "t" + 0, V "t$b", V "t$e", V "flg", V "alc", V "lenp" + 0, V "lenp$b", V "lenp$e", V "err" + 0, V "err$b", V "err$e"] ;;
     (G "ret_write_any" ::= G "ret_write_one" + 0 ;;
      G "ret_write_any$b" ::= G "ret_write_one$b" ;;
      G "ret_write_any$e" ::= G "ret_write_one$e") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   IF (BV.band 32 (V "flg") 1 !=? 0) (
     STOP) (
     CALL "write_doc_flat" [V "doc" + 0, V "doc$b", V "doc$e", V "flg", V "alc", V "lenp" + 0, V "lenp$b", V "lenp$e", V "err" + 0, V "err$b", V "err$e"] ;;
     (G "ret_write_any" ::= G "ret_write_doc_flat" + 0 ;;
      G "ret_write_any$b" ::= G "ret_write_doc_flat$b" ;;
      G "ret_write_any$e" ::= G "ret_write_doc_flat$e") ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
  G "stk_top" ::= V "$sp"

/-- `write_any` of the library code, flag 2 (every non-ASCII character escaped), default allocator, on a
document `make_tree` makes from the input. The root is a map when `in[0]`
is odd, else a list. Then, from `in[1]`, tokens `t = in[i] & 7`: 0 a
string of `in[i+1]` bytes (cut to what is left) from `in[i+2]`, a null
when not well-formed; 1, 2 an unsigned, signed integer from the next 8
bytes; 3 true; 4 false; 5 null; 6 opens a list (a map when `in[i] & 8`),
a null when 4 are open already; 7 closes the innermost open one (ignored
at the root). A string or integer token cut short ends the tokens. In a map
every value is preceded by the key `k`. Strings point into the input. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("g_ti" : GVar), ("g_esc_d" : GVar), ("g_esc_d$b" : GVar), ("g_esc_d$e" : GVar), ("g_esc_ds" : GVar), ("g_esc_ds$b" : GVar), ("g_esc_ds$e" : GVar), ("g_esc_u" : GVar), ("g_esc_u$b" : GVar), ("g_esc_u$e" : GVar), ("g_esc_us" : GVar), ("g_esc_us$b" : GVar), ("g_esc_us$e" : GVar), ("g_hexpair" : GVar), ("g_hexpair$b" : GVar), ("g_hexpair$e" : GVar), ("g_short_esc" : GVar), ("g_short_esc$b" : GVar), ("g_short_esc$e" : GVar), ("g_duo" : GVar), ("g_duo$b" : GVar), ("g_duo$e" : GVar), ("g_wmsgs" : GVar), ("g_wmsgs$b" : GVar), ("g_wmsgs$e" : GVar), ("ret_esc_for" : GVar), ("ret_esc_for$b" : GVar), ("ret_esc_for$e" : GVar), ("ret_put_quoted" : GVar), ("ret_put_quoted$b" : GVar), ("ret_put_quoted$e" : GVar), ("ret_dig8" : GVar), ("ret_dig8$b" : GVar), ("ret_dig8$e" : GVar), ("ret_dig4" : GVar), ("ret_dig4$b" : GVar), ("ret_dig4$e" : GVar), ("ret_dig_upto8" : GVar), ("ret_dig_upto8$b" : GVar), ("ret_dig_upto8$e" : GVar), ("ret_dig5to8" : GVar), ("ret_dig5to8$b" : GVar), ("ret_dig5to8$e" : GVar), ("ret_put_u64" : GVar), ("ret_put_u64$b" : GVar), ("ret_put_u64$e" : GVar), ("ret_put_number" : GVar), ("ret_put_number$b" : GVar), ("ret_put_number$e" : GVar), ("ret_put_null" : GVar), ("ret_put_null$b" : GVar), ("ret_put_null$e" : GVar), ("ret_put_bool" : GVar), ("ret_put_bool$b" : GVar), ("ret_put_bool$e" : GVar), ("ret_write_one" : GVar), ("ret_write_one$b" : GVar), ("ret_write_one$e" : GVar), ("ret_write_doc_flat" : GVar), ("ret_write_doc_flat$b" : GVar), ("ret_write_doc_flat$e" : GVar), ("ret_write_any" : GVar), ("ret_write_any$b" : GVar), ("ret_write_any$e" : GVar), ("ret_ceil_to" : GVar), ("ret_well_formed" : GVar), ("ret_load_le" : GVar), ("g_nv" : GVar), ("g_vals" : GVar), ("g_vals$b" : GVar), ("g_vals$e" : GVar), ("g_stk" : GVar), ("g_stk$b" : GVar), ("g_stk$e" : GVar), ("g_cnt" : GVar), ("g_cnt$b" : GVar), ("g_cnt$e" : GVar), ("g_obj" : GVar), ("g_obj$b" : GVar), ("g_obj$e" : GVar), ("g_key" : GVar), ("g_key$b" : GVar), ("g_key$e" : GVar), ("h_kind" : GVar), ("h_code" : GVar), ("h_len" : GVar), ("h_doc" : GVar), ("h_doc$b" : GVar), ("h_doc$e" : GVar), ("h_t" : GVar), ("h_t$b" : GVar), ("h_t$e" : GVar), ("h_lenp" : GVar), ("h_lenp$b" : GVar), ("h_lenp$e" : GVar), ("h_err" : GVar), ("h_err$b" : GVar), ("h_err$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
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
    (("well_formed", proc ["s", "s$b", "s$e", "n"] ["i", "c", "c1", "c2", "c3", "$a", "$v"] well_formedBody) : PName × Proc),
    (("load_le", proc ["p", "p$b", "p$e"] ["v", "k", "b", "$a", "$v"] load_leBody) : PName × Proc),
    (("close_level", proc ["k"] ["c", "cn", "o", "$a", "$v"] close_levelBody) : PName × Proc),
    (("make_tree", proc ["in", "in$b", "in$e", "n"] ["p", "p$b", "p$e", "d", "i", "b", "t", "o", "len", "x", "go", "$a", "$v"] make_treeBody) : PName × Proc),
    (("esc_for", proc ["flg"] ["$a", "$v"] esc_forBody) : PName × Proc),
    (("put_quoted", proc ["cur", "cur$b", "cur$e", "str", "str$b", "str$e", "len", "esct", "esct$b", "esct$e"] [("e" : Var), ("e$b" : Var), ("e$e" : Var), ("st" : Var), ("stop" : Var), ("i" : Var), ("c" : Var), ("x" : Var), ("y" : Var), ("a" : Var), ("b" : Var), ("d" : Var), ("f" : Var), ("u" : Var), ("hi" : Var), ("lo" : Var), ("$a" : Var), ("$v" : Var)] put_quotedBody) : PName × Proc),
    (("dig8", proc ["v", "buf", "buf$b", "buf$e"] ["aa", "bb", "cc", "dd", "q4h", "q4m", "q4l", "lz", "y", "$a", "$v"] dig8Body) : PName × Proc),
    (("dig4", proc ["v", "buf", "buf$b", "buf$e"] ["aa", "bb", "cc", "dd", "q4h", "q4m", "q4l", "lz", "y", "$a", "$v"] dig4Body) : PName × Proc),
    (("dig_upto8", proc ["v", "buf", "buf$b", "buf$e"] ["aa", "bb", "cc", "dd", "q4h", "q4m", "q4l", "lz", "y", "$a", "$v"] dig_upto8Body) : PName × Proc),
    (("dig5to8", proc ["v", "buf", "buf$b", "buf$e"] ["aa", "bb", "cc", "dd", "q4h", "q4m", "q4l", "lz", "y", "$a", "$v"] dig5to8Body) : PName × Proc),
    (("put_u64", proc ["v", "buf", "buf$b", "buf$e"] ["t", "hgh", "mid", "low", "$a", "$v"] put_u64Body) : PName × Proc),
    (("put_number", proc ["cur", "cur$b", "cur$e", "val", "val$b", "val$e", "flg"] ["t", "pos", "neg", "sgn", "$a", "$v"] put_numberBody) : PName × Proc),
    (("put_null", proc ["cur", "cur$b", "cur$e"] ["$a", "$v"] put_nullBody) : PName × Proc),
    (("put_bool", proc ["cur", "cur$b", "cur$e", "b"] ["$a", "$v"] put_boolBody) : PName × Proc),
    (("write_one", proc ["val", "val$b", "val$e", "flg", "alc", "lenp", "lenp$b", "lenp$e", "err", "err$b", "err$e"] [("hdr" : Var), ("hdr$b" : Var), ("hdr$e" : Var), ("cur" : Var), ("cur$b" : Var), ("cur$e" : Var), ("str" : Var), ("str$b" : Var), ("str$e" : Var), ("esct" : Var), ("esct$b" : Var), ("esct$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("mp" : Var), ("mp$b" : Var), ("mp$e" : Var), ("ty" : Var), ("len" : Var), ("x" : Var), ("lbl" : Var), ("$a" : Var), ("$v" : Var)] write_oneBody) : PName × Proc),
    (("ceil_to", proc ["size", "unit"] ["$a", "$v"] ceil_toBody) : PName × Proc),
    (("write_doc_flat", proc ["doc", "doc$b", "doc$e", "flg", "alc", "lenp", "lenp$b", "lenp$e", "err", "err$b", "err$e"] [("hdr" : Var), ("hdr$b" : Var), ("hdr$e" : Var), ("cur" : Var), ("cur$b" : Var), ("cur$e" : Var), ("end" : Var), ("end$b" : Var), ("end$e" : Var), ("tmp" : Var), ("tmp$b" : Var), ("tmp$e" : Var), ("ctx" : Var), ("ctx$b" : Var), ("ctx$e" : Var), ("ctmp" : Var), ("ctmp$b" : Var), ("ctmp$e" : Var), ("val" : Var), ("val$b" : Var), ("val$e" : Var), ("str" : Var), ("str$b" : Var), ("str$e" : Var), ("esct" : Var), ("esct$b" : Var), ("esct$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("mp" : Var), ("mp$b" : Var), ("mp$e" : Var), ("ty" : Var), ("clen2" : Var), ("clen3" : Var), ("obj" : Var), ("obj3" : Var), ("key" : Var), ("alen" : Var), ("inc" : Var), ("clen" : Var), ("ext" : Var), ("len" : Var), ("x" : Var), ("lbl" : Var), ("st" : Var), ("next" : Var), ("$a" : Var), ("$v" : Var)] write_doc_flatBody) : PName × Proc),
    (("write_any", proc ["doc", "doc$b", "doc$e", "flg", "alcp", "alcp$b", "alcp$e", "lenp", "lenp$b", "lenp$e", "err", "err$b", "err$e"] ["derr", "derr$b", "derr$e", "dlen", "dlen$b", "dlen$e", "t", "t$b", "t$e", "alc", "x", "$a", "$v", "$sp"] write_anyBody) : PName × Proc)]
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
  1 + (256) * σ.gv "$n" + 8192 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T669
