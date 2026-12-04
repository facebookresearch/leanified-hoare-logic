/-
  memsafe benchmark `memsafe_812`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T812Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T812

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
   (CALL "galloc" [21] ;;
    (G "g_userc" ::= G "ret_galloc" + 0 ;;
     G "g_userc$b" ::= G "ret_galloc$b" ;;
     G "g_userc$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 46 ;;
     "$a" ::= G "g_userc" + 0 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 0 &&? G "g_userc" + 0 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 33 ;;
     "$a" ::= G "g_userc" + 1 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 1 &&? G "g_userc" + 1 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 35 ;;
     "$a" ::= G "g_userc" + 2 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 2 &&? G "g_userc" + 2 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 36 ;;
     "$a" ::= G "g_userc" + 3 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 3 &&? G "g_userc" + 3 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 37 ;;
     "$a" ::= G "g_userc" + 4 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 4 &&? G "g_userc" + 4 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 38 ;;
     "$a" ::= G "g_userc" + 5 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 5 &&? G "g_userc" + 5 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 39 ;;
     "$a" ::= G "g_userc" + 6 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 6 &&? G "g_userc" + 6 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_userc" + 7 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 7 &&? G "g_userc" + 7 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 43 ;;
     "$a" ::= G "g_userc" + 8 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 8 &&? G "g_userc" + 8 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 47 ;;
     "$a" ::= G "g_userc" + 9 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 9 &&? G "g_userc" + 9 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 61 ;;
     "$a" ::= G "g_userc" + 10 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 10 &&? G "g_userc" + 10 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 63 ;;
     "$a" ::= G "g_userc" + 11 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 11 &&? G "g_userc" + 11 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 94 ;;
     "$a" ::= G "g_userc" + 12 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 12 &&? G "g_userc" + 12 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 95 ;;
     "$a" ::= G "g_userc" + 13 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 13 &&? G "g_userc" + 13 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 96 ;;
     "$a" ::= G "g_userc" + 14 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 14 &&? G "g_userc" + 14 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 123 ;;
     "$a" ::= G "g_userc" + 15 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 15 &&? G "g_userc" + 15 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 124 ;;
     "$a" ::= G "g_userc" + 16 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 16 &&? G "g_userc" + 16 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 125 ;;
     "$a" ::= G "g_userc" + 17 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 17 &&? G "g_userc" + 17 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 126 ;;
     "$a" ::= G "g_userc" + 18 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 18 &&? G "g_userc" + 18 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 45 ;;
     "$a" ::= G "g_userc" + 19 ;;
     ASSERT (G "g_userc$b" <=? G "g_userc" + 19 &&? G "g_userc" + 19 + 1 <=? G "g_userc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "calloc" [1, 584] ;;
    (G "h_cx" ::= G "ret_calloc" + 0 ;;
     G "h_cx$b" ::= G "ret_calloc$b" ;;
     G "h_cx$e" ::= G "ret_calloc$e") ;;
    ("$v" ::= G "$in" ;;
     "$a" ::= G "h_cx" + 0 ;;
     ASSERT (G "h_cx$b" <=? G "h_cx" + 0 &&? G "h_cx" + 0 + 8 <=? G "h_cx$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "$in$b" ;;
     "mend"⟦V "$a"⟧ ::= G "$in$e" ;;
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
     "$a" ::= G "h_cx" + 8 ;;
     ASSERT (G "h_cx$b" <=? G "h_cx" + 8 &&? G "h_cx" + 8 + 4 <=? G "h_cx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "$v" ::= 0 ;;
    "$a" ::= G "h_cx" + 20 ;;
    ASSERT (G "h_cx$b" <=? G "h_cx" + 20 &&? G "h_cx" + 20 + 4 <=? G "h_cx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   (CALL "alloca" [4] ;;
    G "h_stop" ::= G "ret_alloca" + 0 ;;
    G "h_stop$b" ::= G "ret_alloca$b" ;;
    G "h_stop$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    G "h_kind" ::= G "ret_alloca" + 0 ;;
    G "h_kind$b" ::= G "ret_alloca$b" ;;
    G "h_kind$e" ::= G "ret_alloca$e") ;;
   G "h_off" ::= 0 ;;
   WHILE (G "h_off" <? G "$n") (
     ("$a" ::= G "$in" + G "h_off" ;;
      ASSERT (G "$in$b" <=? G "$in" + G "h_off" &&? G "$in" + G "h_off" + 1 <=? G "$in$e") ;;
      G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (G "h_c" ==? 60) (
       CALL "angle_ref" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_off", G "$n", G "h_stop" + 0, G "h_stop$b", G "h_stop$e", G "h_kind" + 0, G "h_kind$b", G "h_kind$e"] ;;
       G "h_r" ::= G "ret_angle_ref" ;;
       G "h_count" ::= BV.add 32 (G "h_count") 1 ;;
       G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_r")) ;;
       WHEN (G "h_r" !=? 0) (
         ("$a" ::= G "h_stop" + 0 ;;
          ASSERT (G "h_stop$b" <=? G "h_stop" + 0 &&? G "h_stop" + 0 + 4 <=? G "h_stop$e") ;;
          G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_e")) ;;
         ("$a" ::= G "h_kind" + 0 ;;
          ASSERT (G "h_kind$b" <=? G "h_kind" + 0 &&? G "h_kind" + 0 + 4 <=? G "h_kind$e") ;;
          G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_e")))) ;;
     G "h_off" ::= G "h_off" + 1)) ;;
  G "stk_top" ::= V "$sp"

def angle_refBody : Cmd :=
  CALL "angle_uri" [V "cx" + 0, V "cx$b", V "cx$e", V "first", V "lim", V "p_stop" + 0, V "p_stop$b", V "p_stop$e"] ;;
  WHEN (G "ret_angle_uri" !=? 0) (
    ("$v" ::= 0 ;;
     "$a" ::= V "p_kind" + 0 ;;
     ASSERT (V "p_kind$b" <=? V "p_kind" + 0 &&? V "p_kind" + 0 + 4 <=? V "p_kind$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_angle_ref" ::= 1 ;;
    RET) ;;
  CALL "angle_mail" [V "cx" + 0, V "cx$b", V "cx$e", V "first", V "lim", V "p_stop" + 0, V "p_stop$b", V "p_stop$e"] ;;
  WHEN (G "ret_angle_mail" !=? 0) (
    ("$v" ::= 1 ;;
     "$a" ::= V "p_kind" + 0 ;;
     ASSERT (V "p_kind$b" <=? V "p_kind" + 0 &&? V "p_kind" + 0 + 4 <=? V "p_kind$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_angle_ref" ::= 1 ;;
    RET) ;;
  G "ret_angle_ref" ::= 0 ;;
  RET

def angle_uriBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "o" ::= BV.add 32 (V "first") 1 ;;
  (("$a" ::= V "txt" + V "first" ;;
    ASSERT (V "txt$b" <=? V "txt" + V "first" &&? V "txt" + V "first" + 1 <=? V "txt$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "a" !=? 60) STOP) ;;
  WHEN (V "lim" <=? V "o") (
    G "ret_angle_uri" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "txt" + V "o" ;;
   ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "a" >? 127) (
    G "ret_angle_uri" ::= 0 ;;
    RET) ;;
  "o" ::= BV.add 32 (V "o") 1 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    WHEN (V "lim" <=? V "o") (
      G "ret_angle_uri" ::= 0 ;;
      RET) ;;
    WHEN (BV.sub 32 (V "o") (V "first") >? 32) (
      G "ret_angle_uri" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "txt" + V "o" ;;
     ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "a" ==? 58 &&? BV.sub 32 (V "o") (V "first") >=? 3) (
      "go" ::= 0) (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (!? (V "a" >=? 65 &&? V "a" <=? 90 ||? V "a" >=? 97 &&? V "a" <=? 122 ||? V "a" >=? 48 &&? V "a" <=? 57)) (
        ("$a" ::= V "txt" + V "o" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "a" !=? 43) (
          ("$a" ::= V "txt" + V "o" ;;
           ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "a" !=? 45) (
            ("$a" ::= V "txt" + V "o" ;;
             ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "a" !=? 46) (
              G "ret_angle_uri" ::= 0 ;;
              RET)))) ;;
      "o" ::= BV.add 32 (V "o") 1)) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? V "lim") (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" ==? 62) (
        "go" ::= 0) (
        "bad" ::= 0 ;;
        ("$a" ::= V "txt" + V "o" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "a" ==? 32 ||? V "a" ==? 9 ||? V "a" ==? 11 ||? V "a" ==? 12) (
          "bad" ::= 1) (
          ("$a" ::= V "txt" + V "o" ;;
           ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "a" <=? 31 ||? V "a" ==? 127) (
            "bad" ::= 1) (
            ("$a" ::= V "txt" + V "o" ;;
             ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "a" ==? 60) ("bad" ::= 1))) ;;
        WHEN (V "bad" ==? 1) (
          G "ret_angle_uri" ::= 0 ;;
          RET) ;;
        "o" ::= BV.add 32 (V "o") 1)) (
      "go" ::= 0)) ;;
  WHEN (V "lim" <=? V "o") (
    G "ret_angle_uri" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "txt" + V "o" ;;
   ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "a" !=? 62) STOP ;;
  ("$v" ::= BV.add 32 (V "o") 1 ;;
   "$a" ::= V "p_stop" + 0 ;;
   ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_angle_uri" ::= 1 ;;
  RET

def angle_mailBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "o" ::= BV.add 32 (V "first") 1 ;;
  (("$a" ::= V "txt" + V "first" ;;
    ASSERT (V "txt$b" <=? V "txt" + V "first" &&? V "txt" + V "first" + 1 <=? V "txt$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "a" !=? 60) STOP) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? V "lim") (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" >=? 65 &&? V "a" <=? 90 ||? V "a" >=? 97 &&? V "a" <=? 122 ||? V "a" >=? 48 &&? V "a" <=? 57) (
        "o" ::= BV.add 32 (V "o") 1) (
        ("$a" ::= V "txt" + V "o" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("hit" ::= 0 ;;
         WHEN (V "a" !=? 0) (
           CALL "find_char" [G "g_userc" + 0, G "g_userc$b", G "g_userc$e", V "a"] ;;
           WHEN (G "ret_find_char" !=? 0) ("hit" ::= 1))) ;;
        IF (V "hit" ==? 1) ("o" ::= BV.add 32 (V "o") 1) ("go" ::= 0))) (
      "go" ::= 0)) ;;
  WHEN (V "o" <=? BV.add 32 (V "first") 1) (
    G "ret_angle_mail" ::= 0 ;;
    RET) ;;
  WHEN (V "lim" <=? V "o") (
    G "ret_angle_mail" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "txt" + V "o" ;;
   ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "a" !=? 64) (
    G "ret_angle_mail" ::= 0 ;;
    RET) ;;
  "o" ::= BV.add 32 (V "o") 1 ;;
  "part" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "o" <? V "lim") (
    ("$a" ::= V "txt" + V "o" ;;
     ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "a" >=? 65 &&? V "a" <=? 90 ||? V "a" >=? 97 &&? V "a" <=? 122 ||? V "a" >=? 48 &&? V "a" <=? 57) (
      "part" ::= V "part" + 1) (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" ==? 45 &&? V "part" >? 0) (
        "part" ::= V "part" + 1) (
        ("$a" ::= V "txt" + V "o" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        "hit" ::= 0 ;;
        WHEN (V "a" ==? 46 &&? V "part" >? 0) (
          ("$a" ::= V "txt" + BV.sub 32 (V "o") 1 ;;
           ASSERT (V "txt$b" <=? V "txt" + BV.sub 32 (V "o") 1 &&? V "txt" + BV.sub 32 (V "o") 1 + 1 <=? V "txt$e") ;;
           "b" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "b" !=? 45) ("hit" ::= 1)) ;;
        IF (V "hit" ==? 1) ("part" ::= 0) ("go" ::= 0))) ;;
    WHEN (V "go" ==? 1) (
      WHEN (V "part" >? 63) (
        G "ret_angle_mail" ::= 0 ;;
        RET) ;;
      "o" ::= BV.add 32 (V "o") 1)) ;;
  WHEN (V "part" <=? 0 ||? V "lim" <=? V "o") (
    G "ret_angle_mail" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "txt" + V "o" ;;
   ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "a" !=? 62) (
    G "ret_angle_mail" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "txt" + BV.sub 32 (V "o") 1 ;;
   ASSERT (V "txt$b" <=? V "txt" + BV.sub 32 (V "o") 1 &&? V "txt" + BV.sub 32 (V "o") 1 + 1 <=? V "txt$e") ;;
   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "b" ==? 45) (
    G "ret_angle_mail" ::= 0 ;;
    RET) ;;
  ("$v" ::= BV.add 32 (V "o") 1 ;;
   "$a" ::= V "p_stop" + 0 ;;
   ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_angle_mail" ::= 1 ;;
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

def row_endBody : Cmd :=
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? G "$n") (
      ("$a" ::= G "$in" + V "o" ;;
       ASSERT (G "$in$b" <=? G "$in" + V "o" &&? G "$in" + V "o" + 1 <=? G "$in$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 10) ("go" ::= 0) ("o" ::= V "o" + 1)) (
      "go" ::= 0)) ;;
  G "ret_row_end" ::= V "o" ;;
  RET

/-- Angle-bracket references: `angle_ref(cx, first, lim, p_stop, p_kind)` at a
`<` (a precondition: any other byte has no defined behaviour, modelled as a
stop) tries `angle_uri` (a scheme of 2 to 32 letters, digits, `+`, `-` or
`.` starting with an ASCII byte, a `:`, then anything but white space,
control bytes and `<` up to `>`) then `angle_mail` (a user part of letters,
digits and the 20 bytes of a global set, `@`, then dot-separated parts of 1
to 63 letters, digits or inner `-`, up to `>`), all below `lim`. On success
the offset past `>` goes to `p_stop` and 0 (address) or 1 (mail) to
`p_kind`. The harness calls it at every `<` of the text with the text's
length as `lim`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_hash" : GVar), ("h_count" : GVar), ("h_off" : GVar), ("h_e" : GVar), ("h_c" : GVar), ("h_r" : GVar), ("ret_row_end" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("h_cx" : GVar), ("h_cx$b" : GVar), ("h_cx$e" : GVar), ("ret_angle_uri" : GVar), ("ret_angle_mail" : GVar), ("ret_angle_ref" : GVar), ("g_userc" : GVar), ("g_userc$b" : GVar), ("g_userc$e" : GVar), ("h_stop" : GVar), ("h_stop$b" : GVar), ("h_stop$e" : GVar), ("h_kind" : GVar), ("h_kind$b" : GVar), ("h_kind$e" : GVar)]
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
    (("angle_ref", proc ["cx", "cx$b", "cx$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e", "p_kind", "p_kind$b", "p_kind$e"] ["$a", "$v"] angle_refBody) : PName × Proc),
    (("angle_uri", proc ["cx", "cx$b", "cx$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e"] ["txt", "txt$b", "txt$e", "tsz", "o", "a", "go", "bad", "$a", "$v"] angle_uriBody) : PName × Proc),
    (("angle_mail", proc ["cx", "cx$b", "cx$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e"] ["txt", "txt$b", "txt$e", "tsz", "o", "a", "b", "go", "part", "hit", "$a", "$v"] angle_mailBody) : PName × Proc),
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["i", "x", "go", "$a", "$v"] find_charBody) : PName × Proc),
    (("row_end", proc ["o"] ["c", "go", "$a", "$v"] row_endBody) : PName × Proc)]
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
  σ.gv "$n" < 2 ^ 32

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T812
