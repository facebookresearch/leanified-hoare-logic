/-
  memsafe benchmark `memsafe_542`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T542Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T542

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
   (((CALL "galloc" [6] ;;
      (G "g_amp" ::= G "ret_galloc" + 0 ;;
       G "g_amp$b" ::= G "ret_galloc$b" ;;
       G "g_amp$e" ::= G "ret_galloc$e") ;;
      ("$v" ::= 38 ;;
       "$a" ::= G "g_amp" + 0 ;;
       ASSERT (G "g_amp$b" <=? G "g_amp" + 0 &&? G "g_amp" + 0 + 1 <=? G "g_amp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 97 ;;
       "$a" ::= G "g_amp" + 1 ;;
       ASSERT (G "g_amp$b" <=? G "g_amp" + 1 &&? G "g_amp" + 1 + 1 <=? G "g_amp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 109 ;;
       "$a" ::= G "g_amp" + 2 ;;
       ASSERT (G "g_amp$b" <=? G "g_amp" + 2 &&? G "g_amp" + 2 + 1 <=? G "g_amp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 112 ;;
       "$a" ::= G "g_amp" + 3 ;;
       ASSERT (G "g_amp$b" <=? G "g_amp" + 3 &&? G "g_amp" + 3 + 1 <=? G "g_amp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 59 ;;
       "$a" ::= G "g_amp" + 4 ;;
       ASSERT (G "g_amp$b" <=? G "g_amp" + 4 &&? G "g_amp" + 4 + 1 <=? G "g_amp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      SKIP) ;;
     (CALL "galloc" [5] ;;
      (G "g_lt" ::= G "ret_galloc" + 0 ;;
       G "g_lt$b" ::= G "ret_galloc$b" ;;
       G "g_lt$e" ::= G "ret_galloc$e") ;;
      ("$v" ::= 38 ;;
       "$a" ::= G "g_lt" + 0 ;;
       ASSERT (G "g_lt$b" <=? G "g_lt" + 0 &&? G "g_lt" + 0 + 1 <=? G "g_lt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 108 ;;
       "$a" ::= G "g_lt" + 1 ;;
       ASSERT (G "g_lt$b" <=? G "g_lt" + 1 &&? G "g_lt" + 1 + 1 <=? G "g_lt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 116 ;;
       "$a" ::= G "g_lt" + 2 ;;
       ASSERT (G "g_lt$b" <=? G "g_lt" + 2 &&? G "g_lt" + 2 + 1 <=? G "g_lt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 59 ;;
       "$a" ::= G "g_lt" + 3 ;;
       ASSERT (G "g_lt$b" <=? G "g_lt" + 3 &&? G "g_lt" + 3 + 1 <=? G "g_lt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      SKIP) ;;
     (CALL "galloc" [5] ;;
      (G "g_gt" ::= G "ret_galloc" + 0 ;;
       G "g_gt$b" ::= G "ret_galloc$b" ;;
       G "g_gt$e" ::= G "ret_galloc$e") ;;
      ("$v" ::= 38 ;;
       "$a" ::= G "g_gt" + 0 ;;
       ASSERT (G "g_gt$b" <=? G "g_gt" + 0 &&? G "g_gt" + 0 + 1 <=? G "g_gt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 103 ;;
       "$a" ::= G "g_gt" + 1 ;;
       ASSERT (G "g_gt$b" <=? G "g_gt" + 1 &&? G "g_gt" + 1 + 1 <=? G "g_gt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 116 ;;
       "$a" ::= G "g_gt" + 2 ;;
       ASSERT (G "g_gt$b" <=? G "g_gt" + 2 &&? G "g_gt" + 2 + 1 <=? G "g_gt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 59 ;;
       "$a" ::= G "g_gt" + 3 ;;
       ASSERT (G "g_gt$b" <=? G "g_gt" + 3 &&? G "g_gt" + 3 + 1 <=? G "g_gt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      SKIP) ;;
     CALL "galloc" [7] ;;
     (G "g_quot" ::= G "ret_galloc" + 0 ;;
      G "g_quot$b" ::= G "ret_galloc$b" ;;
      G "g_quot$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 38 ;;
      "$a" ::= G "g_quot" + 0 ;;
      ASSERT (G "g_quot$b" <=? G "g_quot" + 0 &&? G "g_quot" + 0 + 1 <=? G "g_quot$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 113 ;;
      "$a" ::= G "g_quot" + 1 ;;
      ASSERT (G "g_quot$b" <=? G "g_quot" + 1 &&? G "g_quot" + 1 + 1 <=? G "g_quot$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 117 ;;
      "$a" ::= G "g_quot" + 2 ;;
      ASSERT (G "g_quot$b" <=? G "g_quot" + 2 &&? G "g_quot" + 2 + 1 <=? G "g_quot$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 111 ;;
      "$a" ::= G "g_quot" + 3 ;;
      ASSERT (G "g_quot$b" <=? G "g_quot" + 3 &&? G "g_quot" + 3 + 1 <=? G "g_quot$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "g_quot" + 4 ;;
      ASSERT (G "g_quot$b" <=? G "g_quot" + 4 &&? G "g_quot" + 4 + 1 <=? G "g_quot$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 59 ;;
      "$a" ::= G "g_quot" + 5 ;;
      ASSERT (G "g_quot$b" <=? G "g_quot" + 5 &&? G "g_quot" + 5 + 1 <=? G "g_quot$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ((CALL "galloc" [5] ;;
      (G "g_set1" ::= G "ret_galloc" + 0 ;;
       G "g_set1$b" ::= G "ret_galloc$b" ;;
       G "g_set1$e" ::= G "ret_galloc$e") ;;
      ("$v" ::= 34 ;;
       "$a" ::= G "g_set1" + 0 ;;
       ASSERT (G "g_set1$b" <=? G "g_set1" + 0 &&? G "g_set1" + 0 + 1 <=? G "g_set1$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 38 ;;
       "$a" ::= G "g_set1" + 1 ;;
       ASSERT (G "g_set1$b" <=? G "g_set1" + 1 &&? G "g_set1" + 1 + 1 <=? G "g_set1$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 60 ;;
       "$a" ::= G "g_set1" + 2 ;;
       ASSERT (G "g_set1$b" <=? G "g_set1" + 2 &&? G "g_set1" + 2 + 1 <=? G "g_set1$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 62 ;;
       "$a" ::= G "g_set1" + 3 ;;
       ASSERT (G "g_set1$b" <=? G "g_set1" + 3 &&? G "g_set1" + 3 + 1 <=? G "g_set1$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      SKIP) ;;
     CALL "galloc" [22] ;;
     (G "g_set2" ::= G "ret_galloc" + 0 ;;
      G "g_set2$b" ::= G "ret_galloc$b" ;;
      G "g_set2$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 126 ;;
      "$a" ::= G "g_set2" + 0 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 0 &&? G "g_set2" + 0 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 45 ;;
      "$a" ::= G "g_set2" + 1 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 1 &&? G "g_set2" + 1 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 95 ;;
      "$a" ::= G "g_set2" + 2 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 2 &&? G "g_set2" + 2 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 46 ;;
      "$a" ::= G "g_set2" + 3 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 3 &&? G "g_set2" + 3 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 43 ;;
      "$a" ::= G "g_set2" + 4 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 4 &&? G "g_set2" + 4 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 33 ;;
      "$a" ::= G "g_set2" + 5 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 5 &&? G "g_set2" + 5 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 42 ;;
      "$a" ::= G "g_set2" + 6 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 6 &&? G "g_set2" + 6 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 40 ;;
      "$a" ::= G "g_set2" + 7 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 7 &&? G "g_set2" + 7 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 41 ;;
      "$a" ::= G "g_set2" + 8 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 8 &&? G "g_set2" + 8 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 44 ;;
      "$a" ::= G "g_set2" + 9 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 9 &&? G "g_set2" + 9 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 37 ;;
      "$a" ::= G "g_set2" + 10 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 10 &&? G "g_set2" + 10 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 35 ;;
      "$a" ::= G "g_set2" + 11 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 11 &&? G "g_set2" + 11 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 64 ;;
      "$a" ::= G "g_set2" + 12 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 12 &&? G "g_set2" + 12 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 63 ;;
      "$a" ::= G "g_set2" + 13 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 13 &&? G "g_set2" + 13 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 61 ;;
      "$a" ::= G "g_set2" + 14 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 14 &&? G "g_set2" + 14 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 59 ;;
      "$a" ::= G "g_set2" + 15 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 15 &&? G "g_set2" + 15 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 58 ;;
      "$a" ::= G "g_set2" + 16 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 16 &&? G "g_set2" + 16 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 47 ;;
      "$a" ::= G "g_set2" + 17 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 17 &&? G "g_set2" + 17 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 44 ;;
      "$a" ::= G "g_set2" + 18 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 18 &&? G "g_set2" + 18 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 43 ;;
      "$a" ::= G "g_set2" + 19 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 19 &&? G "g_set2" + 19 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 36 ;;
      "$a" ::= G "g_set2" + 20 ;;
      ASSERT (G "g_set2$b" <=? G "g_set2" + 20 &&? G "g_set2" + 20 + 1 <=? G "g_set2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "alloca" [280] ;;
    (G "h_w" ::= G "ret_alloca" + 0 ;;
     G "h_w$b" ::= G "ret_alloca$b" ;;
     G "h_w$e" ::= G "ret_alloca$e") ;;
    CALL "init_out" [G "h_w" + 0, G "h_w$b", G "h_w$e"]) ;;
   (CALL "alloca" [4] ;;
    G "h_stop" ::= G "ret_alloca" + 0 ;;
    G "h_stop$b" ::= G "ret_alloca$b" ;;
    G "h_stop$e" ::= G "ret_alloca$e") ;;
   CALL "galloc" [3] ;;
   (G "g_repl" ::= G "ret_galloc" + 0 ;;
    G "g_repl$b" ::= G "ret_galloc$b" ;;
    G "g_repl$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 239 ;;
    "$a" ::= G "g_repl" + 0 ;;
    ASSERT (G "g_repl$b" <=? G "g_repl" + 0 &&? G "g_repl" + 0 + 1 <=? G "g_repl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 191 ;;
    "$a" ::= G "g_repl" + 1 ;;
    ASSERT (G "g_repl$b" <=? G "g_repl" + 1 &&? G "g_repl" + 1 + 1 <=? G "g_repl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 189 ;;
    "$a" ::= G "g_repl" + 2 ;;
    ASSERT (G "g_repl$b" <=? G "g_repl" + 2 &&? G "g_repl" + 2 + 1 <=? G "g_repl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "h_off" ::= 0 ;;
   WHILE (G "h_off" <? G "$n") (
     ("$a" ::= G "$in" + G "h_off" ;;
      ASSERT (G "$in$b" <=? G "$in" + G "h_off" &&? G "$in" + G "h_off" + 1 <=? G "$in$e") ;;
      G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (G "h_c" ==? 38) (
       CALL "ref_at" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_off", G "$n", G "h_stop" + 0, G "h_stop$b", G "h_stop$e"] ;;
       WHEN (G "ret_ref_at" !=? 0) (
         ("$a" ::= G "$in" + (G "h_off" + 1) ;;
          ASSERT (G "$in$b" <=? G "$in" + (G "h_off" + 1) &&? G "$in" + (G "h_off" + 1) + 1 <=? G "$in$e") ;;
          G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (G "h_c" ==? 35) (
           ("$a" ::= G "h_stop" + 0 ;;
            ASSERT (G "h_stop$b" <=? G "h_stop" + 0 &&? G "h_stop" + 0 + 4 <=? G "h_stop$e") ;;
            G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           CALL "emit_ref" [G "h_w" + 0, G "h_w$b", G "h_w$e", G "$in" + G "h_off", G "$in$b", G "$in$e", BV.sub 32 (G "h_e") (G "h_off")]))) ;;
     G "h_off" ::= G "h_off" + 1)) ;;
  G "stk_top" ::= V "$sp"

def emit_refBody : Cmd :=
  ("$a" ::= V "w" + 16 ;;
   ASSERT (V "w$b" <=? V "w" + 16 &&? V "w" + 16 + 4 <=? V "w$e") ;;
   "fl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (BV.band 32 (V "fl") 8 !=? 0) (
    CALL "emit_raw" [V "w" + 0, V "w$b", V "w$e", V "s" + 0, V "s$b", V "s$e", V "k"] ;;
    RET) ;;
  "a" ::= 0 ;;
  WHEN (V "k" >? 3) (
    "$a" ::= V "s" + 1 ;;
    ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "k" >? 3 &&? V "a" ==? 35) (
    "cp" ::= 0 ;;
    ("$a" ::= V "s" + 2 ;;
     ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "a" ==? 120) (
      "a" ::= 1) (
      ("$a" ::= V "s" + 2 ;;
       ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" ==? 88) ("a" ::= 1) ("a" ::= 0)) ;;
    IF (V "a" ==? 1) (
      "i" ::= 3 ;;
      WHILE (V "i" <? BV.sub 32 (V "k") 1) (
        (("$a" ::= V "s" + V "i" ;;
          ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
          "a" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "a" >=? 128) ("a" ::= V "a" - 256)) ;;
        CALL "hex_digit" [V "a"] ;;
        "cp" ::= BV.add 32 (BV.mul 32 16 (V "cp")) (G "ret_hex_digit") ;;
        "i" ::= BV.add 32 (V "i") 1)) (
      "i" ::= 2 ;;
      WHILE (V "i" <? BV.sub 32 (V "k") 1) (
        (("$a" ::= V "s" + V "i" ;;
          ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
          "a" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "a" >=? 128) ("a" ::= V "a" - 256)) ;;
        "cp" ::= BV.add 32 (BV.mul 32 10 (V "cp")) (BV.cast 32 (V "a" - 48)) ;;
        "i" ::= BV.add 32 (V "i") 1)) ;;
    CALL "emit_cp" [V "w" + 0, V "w$b", V "w$e", V "cp"] ;;
    RET) (
    STOP)

def emit_cpBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("u" ::= G "ret_alloca" + 0 ;;
    "u$b" ::= G "ret_alloca$b" ;;
    "u$e" ::= G "ret_alloca$e") ;;
   IF (V "cp" <=? 127) (
     "k" ::= 1 ;;
     "$v" ::= V "cp" ;;
     "$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 1 <=? V "u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) (
     IF (V "cp" <=? 2047) (
       "k" ::= 2 ;;
       ("$v" ::= BV.bor 32 192 (BV.band 32 (BV.lshr 32 (V "cp") 6) 31) ;;
        "$a" ::= V "u" + 0 ;;
        ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 1 <=? V "u$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "$v" ::= BV.add 32 128 (BV.band 32 (V "cp") 63) ;;
       "$a" ::= V "u" + 1 ;;
       ASSERT (V "u$b" <=? V "u" + 1 &&? V "u" + 1 + 1 <=? V "u$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) (
       IF (V "cp" <=? 65535) (
         "k" ::= 3 ;;
         ("$v" ::= BV.bor 32 224 (BV.band 32 (BV.lshr 32 (V "cp") 12) 15) ;;
          "$a" ::= V "u" + 0 ;;
          ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 1 <=? V "u$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= BV.add 32 128 (BV.band 32 (BV.lshr 32 (V "cp") 6) 63) ;;
          "$a" ::= V "u" + 1 ;;
          ASSERT (V "u$b" <=? V "u" + 1 &&? V "u" + 1 + 1 <=? V "u$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "$v" ::= BV.add 32 128 (BV.band 32 (V "cp") 63) ;;
         "$a" ::= V "u" + 2 ;;
         ASSERT (V "u$b" <=? V "u" + 2 &&? V "u" + 2 + 1 <=? V "u$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) (
         "k" ::= 4 ;;
         ("$v" ::= BV.bor 32 240 (BV.band 32 (BV.lshr 32 (V "cp") 18) 7) ;;
          "$a" ::= V "u" + 0 ;;
          ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 1 <=? V "u$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= BV.add 32 128 (BV.band 32 (BV.lshr 32 (V "cp") 12) 63) ;;
          "$a" ::= V "u" + 1 ;;
          ASSERT (V "u$b" <=? V "u" + 1 &&? V "u" + 1 + 1 <=? V "u$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= BV.add 32 128 (BV.band 32 (BV.lshr 32 (V "cp") 6) 63) ;;
          "$a" ::= V "u" + 2 ;;
          ASSERT (V "u$b" <=? V "u" + 2 &&? V "u" + 2 + 1 <=? V "u$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "$v" ::= BV.add 32 128 (BV.band 32 (V "cp") 63) ;;
         "$a" ::= V "u" + 3 ;;
         ASSERT (V "u$b" <=? V "u" + 3 &&? V "u" + 3 + 1 <=? V "u$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP))) ;;
   IF (V "cp" >? 0 &&? V "cp" <=? 1114111) (
     CALL "emit_esc" [V "w" + 0, V "w$b", V "w$e", V "u" + 0, V "u$b", V "u$e", V "k"]) (
     CALL "emit_esc" [V "w" + 0, V "w$b", V "w$e", G "g_repl" + 0, G "g_repl$b", G "g_repl$e", 3])) ;;
  G "stk_top" ::= V "$sp"

def hex_digitBody : Cmd :=
  WHEN (V "ch" >=? 48 &&? V "ch" <=? 57) (
    G "ret_hex_digit" ::= BV.cast 32 (V "ch" - 48) ;;
    RET) ;;
  IF (V "ch" >=? 65 &&? V "ch" <=? 90) (
    G "ret_hex_digit" ::= BV.cast 32 (V "ch" - 65 + 10) ;;
    RET) (
    G "ret_hex_digit" ::= BV.cast 32 (V "ch" - 97 + 10) ;;
    RET)

def ref_hexBody : Cmd :=
  "o" ::= V "first" ;;
  SKIP ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? V "lim") (
      ("$a" ::= V "s" + V "o" ;;
       ASSERT (V "s$b" <=? V "s" + V "o" &&? V "s" + V "o" + 1 <=? V "s$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF ((V "a" >=? 48 &&? V "a" <=? 57 ||? V "a" >=? 65 &&? V "a" <=? 70 ||? V "a" >=? 97 &&? V "a" <=? 102) &&? BV.sub 32 (V "o") (V "first") <=? 8) (
        "o" ::= BV.add 32 (V "o") 1) (
        "go" ::= 0)) (
      "go" ::= 0)) ;;
  IF (BV.sub 32 (V "o") (V "first") >=? 1 &&? BV.sub 32 (V "o") (V "first") <=? 6) (
    ("$v" ::= V "o" ;;
     "$a" ::= V "p_stop" + 0 ;;
     ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_ref_hex" ::= 1 ;;
    RET) (
    G "ret_ref_hex" ::= 0 ;;
    RET)

def ref_decBody : Cmd :=
  "o" ::= V "first" ;;
  SKIP ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? V "lim") (
      ("$a" ::= V "s" + V "o" ;;
       ASSERT (V "s$b" <=? V "s" + V "o" &&? V "s" + V "o" + 1 <=? V "s$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" >=? 48 &&? V "a" <=? 57 &&? BV.sub 32 (V "o") (V "first") <=? 8) (
        "o" ::= BV.add 32 (V "o") 1) (
        "go" ::= 0)) (
      "go" ::= 0)) ;;
  IF (BV.sub 32 (V "o") (V "first") >=? 1 &&? BV.sub 32 (V "o") (V "first") <=? 7) (
    ("$v" ::= V "o" ;;
     "$a" ::= V "p_stop" + 0 ;;
     ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_ref_dec" ::= 1 ;;
    RET) (
    G "ret_ref_dec" ::= 0 ;;
    RET)

def ref_wordBody : Cmd :=
  "o" ::= V "first" ;;
  IF (V "o" <? V "lim") (
    ("$a" ::= V "s" + V "o" ;;
     ASSERT (V "s$b" <=? V "s" + V "o" &&? V "s" + V "o" + 1 <=? V "s$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "a" >=? 65 &&? V "a" <=? 90 ||? V "a" >=? 97 &&? V "a" <=? 122) (
      "o" ::= BV.add 32 (V "o") 1) (
      G "ret_ref_word" ::= 0 ;;
      RET)) (
    G "ret_ref_word" ::= 0 ;;
    RET) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? V "lim") (
      ("$a" ::= V "s" + V "o" ;;
       ASSERT (V "s$b" <=? V "s" + V "o" &&? V "s" + V "o" + 1 <=? V "s$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF ((V "a" >=? 65 &&? V "a" <=? 90 ||? V "a" >=? 97 &&? V "a" <=? 122 ||? V "a" >=? 48 &&? V "a" <=? 57) &&? BV.sub 32 (V "o") (V "first") <=? 48) (
        "o" ::= BV.add 32 (V "o") 1) (
        "go" ::= 0)) (
      "go" ::= 0)) ;;
  IF (BV.sub 32 (V "o") (V "first") >=? 2 &&? BV.sub 32 (V "o") (V "first") <=? 48) (
    ("$v" ::= V "o" ;;
     "$a" ::= V "p_stop" + 0 ;;
     ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_ref_word" ::= 1 ;;
    RET) (
    G "ret_ref_word" ::= 0 ;;
    RET)

def ref_strBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("at" ::= G "ret_alloca" + 0 ;;
    "at$b" ::= G "ret_alloca$b" ;;
    "at$e" ::= G "ret_alloca$e") ;;
   "o" ::= V "first" ;;
   ("$a" ::= V "s" + V "o" ;;
    ASSERT (V "s$b" <=? V "s" + V "o" &&? V "s" + V "o" + 1 <=? V "s$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "a" !=? 38) STOP ;;
   "o" ::= BV.add 32 (V "o") 1 ;;
   ("$v" ::= V "o" ;;
    "$a" ::= V "at" + 0 ;;
    ASSERT (V "at$b" <=? V "at" + 0 &&? V "at" + 0 + 4 <=? V "at$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   "b" ::= 0 ;;
   WHEN (BV.add 32 (V "o") 2 <? V "lim") (
     ("$a" ::= V "s" + V "o" ;;
      ASSERT (V "s$b" <=? V "s" + V "o" &&? V "s" + V "o" + 1 <=? V "s$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "a" ==? 35) (
       ("$a" ::= V "s" + BV.add 32 (V "o") 1 ;;
        ASSERT (V "s$b" <=? V "s" + BV.add 32 (V "o") 1 &&? V "s" + BV.add 32 (V "o") 1 + 1 <=? V "s$e") ;;
        "a" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "a" ==? 120) (
         "b" ::= 1) (
         ("$a" ::= V "s" + BV.add 32 (V "o") 1 ;;
          ASSERT (V "s$b" <=? V "s" + BV.add 32 (V "o") 1 &&? V "s" + BV.add 32 (V "o") 1 + 1 <=? V "s$e") ;;
          "a" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "a" ==? 88) ("b" ::= 1)))) ;;
   IF (V "b" ==? 1) (
     CALL "ref_hex" [V "cx" + 0, V "cx$b", V "cx$e", V "s" + 0, V "s$b", V "s$e", BV.add 32 (V "o") 2, V "lim", V "at" + 0, V "at$b", V "at$e"] ;;
     "ok" ::= G "ret_ref_hex") (
     WHEN (BV.add 32 (V "o") 1 <? V "lim") (
       ("$a" ::= V "s" + V "o" ;;
        ASSERT (V "s$b" <=? V "s" + V "o" &&? V "s" + V "o" + 1 <=? V "s$e") ;;
        "a" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "a" ==? 35) ("b" ::= 2)) ;;
     IF (V "b" ==? 2) (
       CALL "ref_dec" [V "cx" + 0, V "cx$b", V "cx$e", V "s" + 0, V "s$b", V "s$e", BV.add 32 (V "o") 1, V "lim", V "at" + 0, V "at$b", V "at$e"] ;;
       "ok" ::= G "ret_ref_dec") (
       CALL "ref_word" [V "cx" + 0, V "cx$b", V "cx$e", V "s" + 0, V "s$b", V "s$e", V "o", V "lim", V "at" + 0, V "at$b", V "at$e"] ;;
       "ok" ::= G "ret_ref_word")) ;;
   ("$a" ::= V "at" + 0 ;;
    ASSERT (V "at$b" <=? V "at" + 0 &&? V "at" + 0 + 4 <=? V "at$e") ;;
    "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ok" !=? 0 &&? V "o" <? V "lim") (
     ("$a" ::= V "s" + V "o" ;;
      ASSERT (V "s$b" <=? V "s" + V "o" &&? V "s" + V "o" + 1 <=? V "s$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "a" ==? 59) (
       ("$v" ::= BV.add 32 (V "o") 1 ;;
        "$a" ::= V "p_stop" + 0 ;;
        ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       G "ret_ref_str" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   G "ret_ref_str" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def ref_atBody : Cmd :=
  ("$a" ::= V "cx" + 0 ;;
   ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
   "txt" ::= A "mem" (V "$a") ;;
   "txt$b" ::= A "mbase" (V "$a") ;;
   "txt$e" ::= A "mend" (V "$a")) ;;
  CALL "ref_str" [V "cx" + 0, V "cx$b", V "cx$e", V "txt" + 0, V "txt$b", V "txt$e", V "first", V "lim", V "p_stop" + 0, V "p_stop$b", V "p_stop$e"] ;;
  G "ret_ref_at" ::= G "ret_ref_str" ;;
  RET

def sinkBody : Cmd :=
  G "h_count" ::= BV.add 32 (G "h_count") 1 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (V "c")) ;;
    "i" ::= BV.add 32 (V "i") 1)

def emit_rawBody : Cmd :=
  ("$a" ::= V "w" + 0 ;;
   ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 8 <=? V "w$e") ;;
   "fp" ::= A "mem" (V "$a") ;;
   "fp$b" ::= A "mbase" (V "$a") ;;
   "fp$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "w" + 8 ;;
   ASSERT (V "w$b" <=? V "w" + 8 &&? V "w" + 8 + 8 <=? V "w$e") ;;
   "ud" ::= A "mem" (V "$a") ;;
   "ud$b" ::= A "mbase" (V "$a") ;;
   "ud$e" ::= A "mend" (V "$a")) ;;
  IF (V "fp" ==? 1) (
    CALL "sink" [V "s" + 0, V "s$b", V "s$e", V "k", V "ud" + 0, V "ud$b", V "ud$e"]) (
    STOP)

def emit_escBody : Cmd :=
  "first" ::= 0 ;;
  "o" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    "go2" ::= 1 ;;
    WHILE (V "go2" ==? 1) (
      IF (BV.add 32 (V "o") 3 <? V "k") (
        (("$a" ::= V "s" + BV.add 32 (V "o") 0 ;;
          ASSERT (V "s$b" <=? V "s" + BV.add 32 (V "o") 0 &&? V "s" + BV.add 32 (V "o") 0 + 1 <=? V "s$e") ;;
          "a" ::= A "mem" (V "$a") + 256 * 0) ;;
         (("$a" ::= V "w" + 24 ;;
           "$v" ::= 256 ;;
           ASSERT (V "$v" >=? 0 &&? V "w$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "w$e") ;;
           "q" ::= V "$a" ;;
           "q$b" ::= V "$a" ;;
           "q$e" ::= V "$a" + V "$v") ;;
          ("$a" ::= V "q" + V "a" ;;
           ASSERT (V "q$b" <=? V "q" + V "a" &&? V "q" + V "a" + 1 <=? V "q$e") ;;
           "e" ::= A "mem" (V "$a") + 256 * 0) ;;
          "e" ::= BV.band 8 (V "e") 1) ;;
         IF (V "e" ==? 0) ("ok" ::= 1) ("ok" ::= 0)) ;;
        WHEN (V "ok" ==? 1) (
          (("$a" ::= V "s" + BV.add 32 (V "o") 1 ;;
            ASSERT (V "s$b" <=? V "s" + BV.add 32 (V "o") 1 &&? V "s" + BV.add 32 (V "o") 1 + 1 <=? V "s$e") ;;
            "a" ::= A "mem" (V "$a") + 256 * 0) ;;
           (("$a" ::= V "w" + 24 ;;
             "$v" ::= 256 ;;
             ASSERT (V "$v" >=? 0 &&? V "w$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "w$e") ;;
             "q" ::= V "$a" ;;
             "q$b" ::= V "$a" ;;
             "q$e" ::= V "$a" + V "$v") ;;
            ("$a" ::= V "q" + V "a" ;;
             ASSERT (V "q$b" <=? V "q" + V "a" &&? V "q" + V "a" + 1 <=? V "q$e") ;;
             "e" ::= A "mem" (V "$a") + 256 * 0) ;;
            "e" ::= BV.band 8 (V "e") 1) ;;
           IF (V "e" ==? 0) ("ok" ::= 1) ("ok" ::= 0)) ;;
          WHEN (V "ok" ==? 1) (
            (("$a" ::= V "s" + BV.add 32 (V "o") 2 ;;
              ASSERT (V "s$b" <=? V "s" + BV.add 32 (V "o") 2 &&? V "s" + BV.add 32 (V "o") 2 + 1 <=? V "s$e") ;;
              "a" ::= A "mem" (V "$a") + 256 * 0) ;;
             (("$a" ::= V "w" + 24 ;;
               "$v" ::= 256 ;;
               ASSERT (V "$v" >=? 0 &&? V "w$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "w$e") ;;
               "q" ::= V "$a" ;;
               "q$b" ::= V "$a" ;;
               "q$e" ::= V "$a" + V "$v") ;;
              ("$a" ::= V "q" + V "a" ;;
               ASSERT (V "q$b" <=? V "q" + V "a" &&? V "q" + V "a" + 1 <=? V "q$e") ;;
               "e" ::= A "mem" (V "$a") + 256 * 0) ;;
              "e" ::= BV.band 8 (V "e") 1) ;;
             IF (V "e" ==? 0) ("ok" ::= 1) ("ok" ::= 0)) ;;
            WHEN (V "ok" ==? 1) (
              ("$a" ::= V "s" + BV.add 32 (V "o") 3 ;;
               ASSERT (V "s$b" <=? V "s" + BV.add 32 (V "o") 3 &&? V "s" + BV.add 32 (V "o") 3 + 1 <=? V "s$e") ;;
               "a" ::= A "mem" (V "$a") + 256 * 0) ;;
              (("$a" ::= V "w" + 24 ;;
                "$v" ::= 256 ;;
                ASSERT (V "$v" >=? 0 &&? V "w$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "w$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               ("$a" ::= V "q" + V "a" ;;
                ASSERT (V "q$b" <=? V "q" + V "a" &&? V "q" + V "a" + 1 <=? V "q$e") ;;
                "e" ::= A "mem" (V "$a") + 256 * 0) ;;
               "e" ::= BV.band 8 (V "e") 1) ;;
              IF (V "e" ==? 0) ("ok" ::= 1) ("ok" ::= 0)))) ;;
        IF (V "ok" ==? 1) ("o" ::= BV.add 32 (V "o") 4) ("go2" ::= 0)) (
        "go2" ::= 0)) ;;
    "go2" ::= 1 ;;
    WHILE (V "go2" ==? 1) (
      IF (V "o" <? V "k") (
        (("$a" ::= V "s" + BV.add 32 (V "o") 0 ;;
          ASSERT (V "s$b" <=? V "s" + BV.add 32 (V "o") 0 &&? V "s" + BV.add 32 (V "o") 0 + 1 <=? V "s$e") ;;
          "a" ::= A "mem" (V "$a") + 256 * 0) ;;
         (("$a" ::= V "w" + 24 ;;
           "$v" ::= 256 ;;
           ASSERT (V "$v" >=? 0 &&? V "w$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "w$e") ;;
           "q" ::= V "$a" ;;
           "q$b" ::= V "$a" ;;
           "q$e" ::= V "$a" + V "$v") ;;
          ("$a" ::= V "q" + V "a" ;;
           ASSERT (V "q$b" <=? V "q" + V "a" &&? V "q" + V "a" + 1 <=? V "q$e") ;;
           "e" ::= A "mem" (V "$a") + 256 * 0) ;;
          "e" ::= BV.band 8 (V "e") 1) ;;
         IF (V "e" ==? 0) ("ok" ::= 1) ("ok" ::= 0)) ;;
        IF (V "ok" ==? 1) ("o" ::= BV.add 32 (V "o") 1) ("go2" ::= 0)) (
        "go2" ::= 0)) ;;
    WHEN (V "first" <? V "o") (
      CALL "emit_raw" [V "w" + 0, V "w$b", V "w$e", V "s" + V "first", V "s$b", V "s$e", BV.sub 32 (V "o") (V "first")]) ;;
    IF (V "o" <? V "k") (
      ("$a" ::= V "s" + V "o" ;;
       ASSERT (V "s$b" <=? V "s" + V "o" &&? V "s" + V "o" + 1 <=? V "s$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" ==? 38) (
        CALL "emit_raw" [V "w" + 0, V "w$b", V "w$e", G "g_amp" + 0, G "g_amp$b", G "g_amp$e", 5]) (
        IF (V "a" ==? 60) (
          CALL "emit_raw" [V "w" + 0, V "w$b", V "w$e", G "g_lt" + 0, G "g_lt$b", G "g_lt$e", 4]) (
          IF (V "a" ==? 62) (
            CALL "emit_raw" [V "w" + 0, V "w$b", V "w$e", G "g_gt" + 0, G "g_gt$b", G "g_gt$e", 4]) (
            WHEN (V "a" ==? 34) (
              CALL "emit_raw" [V "w" + 0, V "w$b", V "w$e", G "g_quot" + 0, G "g_quot$b", G "g_quot$e", 6])))) ;;
      "o" ::= BV.add 32 (V "o") 1 ;;
      "first" ::= V "o") (
      "go" ::= 0))

def init_outBody : Cmd :=
  ("fp" ::= 1 ;;
   "fp$b" ::= 0 ;;
   "fp$e" ::= 0) ;;
  ("$v" ::= V "fp" ;;
   "$a" ::= V "w" + 0 ;;
   ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 8 <=? V "w$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "fp$b" ;;
   "mend"⟦V "$a"⟧ ::= V "fp$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("nul" ::= 0 ;;
   "nul$b" ::= 0 ;;
   "nul$e" ::= 0) ;;
  ("$v" ::= V "nul" ;;
   "$a" ::= V "w" + 8 ;;
   ASSERT (V "w$b" <=? V "w" + 8 &&? V "w" + 8 + 8 <=? V "w$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "nul$b" ;;
   "mend"⟦V "$a"⟧ ::= V "nul$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "w" + 16 ;;
   ASSERT (V "w$b" <=? V "w" + 16 &&? V "w" + 16 + 4 <=? V "w$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "w" + 20 ;;
   ASSERT (V "w$b" <=? V "w" + 20 &&? V "w" + 20 + 4 <=? V "w$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "w" + 24 ;;
   "$v" ::= 256 ;;
   ASSERT (V "$v" >=? 0 &&? V "w$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "w$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  CALL "memset" [V "q" + 0, V "q$b", V "q$e", 0, 256] ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 256) (
    CALL "find_char" [G "g_set1" + 0, G "g_set1$b", G "g_set1$e", V "i"] ;;
    WHEN (G "ret_find_char" !=? 0) (
      ("$a" ::= V "w" + 24 ;;
       "$v" ::= 256 ;;
       ASSERT (V "$v" >=? 0 &&? V "w$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "w$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$a" ::= V "q" + V "i" ;;
       ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
       "v" ::= A "mem" (V "$a") + 256 * 0) ;;
      "$v" ::= BV.bor 8 (V "v") 1 ;;
      "$a" ::= V "q" + V "i" ;;
      ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    WHEN (!? (V "i" >=? 65 &&? V "i" <=? 90 ||? V "i" >=? 97 &&? V "i" <=? 122 ||? V "i" >=? 48 &&? V "i" <=? 57)) (
      CALL "find_char" [G "g_set2" + 0, G "g_set2$b", G "g_set2$e", V "i"] ;;
      WHEN (G "ret_find_char" ==? 0) (
        ("$a" ::= V "w" + 24 ;;
         "$v" ::= 256 ;;
         ASSERT (V "$v" >=? 0 &&? V "w$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "w$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$a" ::= V "q" + V "i" ;;
         ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
         "v" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.bor 8 (V "v") 2 ;;
        "$a" ::= V "q" + V "i" ;;
        ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) ;;
    "i" ::= V "i" + 1)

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

/-- Numeric references to text: at every `&` of the text that the recogniser of
the library code accepts and whose next byte is `#`, the harness calls
`emit_ref(w, s, k)` on the reference (`k` bytes from `s`), which computes the
code point from its digits (`&#x...;` hex, `&#...;` decimal, 32-bit
unsigned), encodes it in 1 to 4 bytes in a local array (or takes a 3-byte
replacement sequence, a global object, for 0 and values past 0x10FFFF) and
writes them through the escaping writer of the library code. A writer
with option bit 8 set writes the reference unchanged; a reference of another
form is looked up in a table that these tasks do not hold (modelled as a
stop: the harness passes numeric references only). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_hash" : GVar), ("h_count" : GVar), ("h_off" : GVar), ("h_e" : GVar), ("h_c" : GVar), ("h_r" : GVar), ("ret_row_end" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("h_cx" : GVar), ("h_cx$b" : GVar), ("h_cx$e" : GVar), ("ret_ref_hex" : GVar), ("ret_ref_dec" : GVar), ("ret_ref_word" : GVar), ("ret_ref_str" : GVar), ("ret_ref_at" : GVar), ("g_amp" : GVar), ("g_amp$b" : GVar), ("g_amp$e" : GVar), ("g_lt" : GVar), ("g_lt$b" : GVar), ("g_lt$e" : GVar), ("g_gt" : GVar), ("g_gt$b" : GVar), ("g_gt$e" : GVar), ("g_quot" : GVar), ("g_quot$b" : GVar), ("g_quot$e" : GVar), ("g_set1" : GVar), ("g_set1$b" : GVar), ("g_set1$e" : GVar), ("g_set2" : GVar), ("g_set2$b" : GVar), ("g_set2$e" : GVar), ("h_w" : GVar), ("h_w$b" : GVar), ("h_w$e" : GVar), ("ret_hex_digit" : GVar), ("g_repl" : GVar), ("g_repl$b" : GVar), ("g_repl$e" : GVar), ("h_stop" : GVar), ("h_stop$b" : GVar), ("h_stop$e" : GVar)]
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
    (("emit_ref", proc ["w", "w$b", "w$e", "s", "s$b", "s$e", "k"] ["fl", "a", "cp", "i", "$a", "$v"] emit_refBody) : PName × Proc),
    (("emit_cp", proc ["w", "w$b", "w$e", "cp"] ["k", "u", "u$b", "u$e", "$a", "$v", "$sp"] emit_cpBody) : PName × Proc),
    (("hex_digit", proc ["ch"] ["$a", "$v"] hex_digitBody) : PName × Proc),
    (("ref_hex", proc ["cx", "cx$b", "cx$e", "s", "s$b", "s$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e"] ["o", "a", "go", "$a", "$v"] ref_hexBody) : PName × Proc),
    (("ref_dec", proc ["cx", "cx$b", "cx$e", "s", "s$b", "s$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e"] ["o", "a", "go", "$a", "$v"] ref_decBody) : PName × Proc),
    (("ref_word", proc ["cx", "cx$b", "cx$e", "s", "s$b", "s$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e"] ["o", "a", "go", "$a", "$v"] ref_wordBody) : PName × Proc),
    (("ref_str", proc ["cx", "cx$b", "cx$e", "s", "s$b", "s$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e"] ["o", "a", "b", "ok", "at", "at$b", "at$e", "$a", "$v", "$sp"] ref_strBody) : PName × Proc),
    (("ref_at", proc ["cx", "cx$b", "cx$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e"] ["txt", "txt$b", "txt$e", "$a", "$v"] ref_atBody) : PName × Proc),
    (("sink", proc ["s", "s$b", "s$e", "k", "user", "user$b", "user$e"] ["i", "c", "$a", "$v"] sinkBody) : PName × Proc),
    (("emit_raw", proc ["w", "w$b", "w$e", "s", "s$b", "s$e", "k"] ["fp", "fp$b", "fp$e", "ud", "ud$b", "ud$e", "$a", "$v"] emit_rawBody) : PName × Proc),
    (("emit_esc", proc ["w", "w$b", "w$e", "s", "s$b", "s$e", "k"] ["first", "o", "a", "e", "ok", "go", "go2", "q", "q$b", "q$e", "$a", "$v"] emit_escBody) : PName × Proc),
    (("init_out", proc ["w", "w$b", "w$e"] ["i", "v", "q", "q$b", "q$e", "fp", "fp$b", "fp$e", "nul", "nul$b", "nul$e", "$a", "$v"] init_outBody) : PName × Proc),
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

end LHL.Bench.Memsafe.T542
