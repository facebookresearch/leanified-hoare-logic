/-
  memsafe benchmark `memsafe_1384`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T1384Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND NCSA
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T1384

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
  (CALL "malloc" [16384] ;;
   (G "h_log" ::= G "ret_malloc" + 0 ;;
    G "h_log$b" ::= G "ret_malloc$b" ;;
    G "h_log$e" ::= G "ret_malloc$e") ;;
   G "h_nl" ::= 0) ;;
  (CALL "galloc" [16 * 69] ;;
   (G "g_names" ::= G "ret_galloc" + 0 ;;
    G "g_names$b" ::= G "ret_galloc$b" ;;
    G "g_names$e" ::= G "ret_galloc$e") ;;
   ((CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 25697 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 100 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_names" + 16 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 16 &&? G "g_names" + 16 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 24 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 24 &&? G "g_names" + 24 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 30067 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 98 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_names" + 32 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 32 &&? G "g_names" + 32 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 40 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 40 &&? G "g_names" + 40 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 30061 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 108 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_names" + 48 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 48 &&? G "g_names" + 48 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 56 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 56 &&? G "g_names" + 56 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 26980 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 118 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_names" + 64 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 64 &&? G "g_names" + 64 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 72 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 72 &&? G "g_names" + 72 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [3] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 29295 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_names" + 80 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 80 &&? G "g_names" + 80 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 88 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 88 &&? G "g_names" + 88 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 28257 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 100 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_names" + 96 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 96 &&? G "g_names" + 96 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 104 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 104 &&? G "g_names" + 104 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 29548 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 104 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 7 ;;
     "$a" ::= G "g_names" + 112 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 112 &&? G "g_names" + 112 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 120 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 120 &&? G "g_names" + 120 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 29554 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 104 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_names" + 128 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 128 &&? G "g_names" + 128 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 136 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 136 &&? G "g_names" + 136 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 25966 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 103 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 9 ;;
     "$a" ::= G "g_names" + 144 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 144 &&? G "g_names" + 144 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 152 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 152 &&? G "g_names" + 152 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 28525 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 100 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_names" + 160 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 160 &&? G "g_names" + 160 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 168 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 168 &&? G "g_names" + 168 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 28536 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 114 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 11 ;;
     "$a" ::= G "g_names" + 176 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 176 &&? G "g_names" + 176 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 184 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 184 &&? G "g_names" + 184 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 28525 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 118 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_names" + 192 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 192 &&? G "g_names" + 192 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 200 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 200 &&? G "g_names" + 200 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1752396385 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 13 ;;
     "$a" ::= G "g_names" + 208 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 208 &&? G "g_names" + 208 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 216 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 216 &&? G "g_names" + 216 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 912548961 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 14 ;;
     "$a" ::= G "g_names" + 224 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 224 &&? G "g_names" + 224 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 232 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 232 &&? G "g_names" + 232 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 912422259 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 15 ;;
     "$a" ::= G "g_names" + 240 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 240 &&? G "g_names" + 240 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 248 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 248 &&? G "g_names" + 248 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 913077613 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 16 ;;
     "$a" ::= G "g_names" + 256 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 256 &&? G "g_names" + 256 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 264 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 264 &&? G "g_names" + 264 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 913729892 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 17 ;;
     "$a" ::= G "g_names" + 272 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 272 &&? G "g_names" + 272 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 280 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 280 &&? G "g_names" + 280 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 875983471 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 18 ;;
     "$a" ::= G "g_names" + 288 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 288 &&? G "g_names" + 288 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 296 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 296 &&? G "g_names" + 296 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 912551521 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 19 ;;
     "$a" ::= G "g_names" + 304 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 304 &&? G "g_names" + 304 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 312 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 312 &&? G "g_names" + 312 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 912814956 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 20 ;;
     "$a" ::= G "g_names" + 320 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 320 &&? G "g_names" + 320 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 328 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 328 &&? G "g_names" + 328 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 912814962 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 21 ;;
     "$a" ::= G "g_names" + 336 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 336 &&? G "g_names" + 336 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 344 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 344 &&? G "g_names" + 344 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 912745838 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 22 ;;
     "$a" ::= G "g_names" + 352 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 352 &&? G "g_names" + 352 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 360 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 360 &&? G "g_names" + 360 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 912551789 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 23 ;;
     "$a" ::= G "g_names" + 368 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 368 &&? G "g_names" + 368 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 376 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 376 &&? G "g_names" + 376 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 913469304 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 24 ;;
     "$a" ::= G "g_names" + 384 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 384 &&? G "g_names" + 384 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 392 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 392 &&? G "g_names" + 392 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 913731437 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 52 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 25 ;;
     "$a" ::= G "g_names" + 400 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 400 &&? G "g_names" + 400 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 408 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 408 &&? G "g_names" + 408 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [7] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1752396385 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 13366 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 26 ;;
     "$a" ::= G "g_names" + 416 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 416 &&? G "g_names" + 416 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 424 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 424 &&? G "g_names" + 424 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 909206892 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 27 ;;
     "$a" ::= G "g_names" + 432 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 432 &&? G "g_names" + 432 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 440 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 440 &&? G "g_names" + 440 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 842229100 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 28 ;;
     "$a" ::= G "g_names" + 448 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 448 &&? G "g_names" + 448 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 456 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 456 &&? G "g_names" + 456 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 875980140 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 29 ;;
     "$a" ::= G "g_names" + 464 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 464 &&? G "g_names" + 464 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 472 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 472 &&? G "g_names" + 472 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 909206882 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 30 ;;
     "$a" ::= G "g_names" + 480 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 480 &&? G "g_names" + 480 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 488 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 488 &&? G "g_names" + 488 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 842229090 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 31 ;;
     "$a" ::= G "g_names" + 496 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 496 &&? G "g_names" + 496 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 504 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 504 &&? G "g_names" + 504 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 875980130 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 32 ;;
     "$a" ::= G "g_names" + 512 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 512 &&? G "g_names" + 512 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 520 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 520 &&? G "g_names" + 520 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 25708 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 119 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 33 ;;
     "$a" ::= G "g_names" + 528 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 528 &&? G "g_names" + 528 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 536 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 536 &&? G "g_names" + 536 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 25708 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 104 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_names" + 544 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 544 &&? G "g_names" + 544 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 552 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 552 &&? G "g_names" + 552 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 25708 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 98 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 35 ;;
     "$a" ::= G "g_names" + 560 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 560 &&? G "g_names" + 560 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 568 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 568 &&? G "g_names" + 568 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 2003068012 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 36 ;;
     "$a" ::= G "g_names" + 576 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 576 &&? G "g_names" + 576 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 584 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 584 &&? G "g_names" + 584 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 2004378732 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 37 ;;
     "$a" ::= G "g_names" + 592 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 592 &&? G "g_names" + 592 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 600 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 600 &&? G "g_names" + 600 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1752720492 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 38 ;;
     "$a" ::= G "g_names" + 608 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 608 &&? G "g_names" + 608 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 616 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 616 &&? G "g_names" + 616 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1652057196 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 39 ;;
     "$a" ::= G "g_names" + 624 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 624 &&? G "g_names" + 624 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 632 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 632 &&? G "g_names" + 632 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1685611628 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 119 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 40 ;;
     "$a" ::= G "g_names" + 640 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 640 &&? G "g_names" + 640 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 648 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 648 &&? G "g_names" + 648 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 29811 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 119 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 41 ;;
     "$a" ::= G "g_names" + 656 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 656 &&? G "g_names" + 656 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 664 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 664 &&? G "g_names" + 664 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 29811 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 104 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_names" + 672 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 672 &&? G "g_names" + 672 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 680 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 680 &&? G "g_names" + 680 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 29811 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 98 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 43 ;;
     "$a" ::= G "g_names" + 688 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 688 &&? G "g_names" + 688 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 696 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 696 &&? G "g_names" + 696 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 2003072115 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 44 ;;
     "$a" ::= G "g_names" + 704 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 704 &&? G "g_names" + 704 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 712 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 712 &&? G "g_names" + 712 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 2004382835 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 45 ;;
     "$a" ::= G "g_names" + 720 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 720 &&? G "g_names" + 720 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 728 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 728 &&? G "g_names" + 728 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1752724595 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 46 ;;
     "$a" ::= G "g_names" + 736 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 736 &&? G "g_names" + 736 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 744 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 744 &&? G "g_names" + 744 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1652061299 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 47 ;;
     "$a" ::= G "g_names" + 752 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 752 &&? G "g_names" + 752 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 760 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 760 &&? G "g_names" + 760 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1685615731 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 119 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 48 ;;
     "$a" ::= G "g_names" + 768 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 768 &&? G "g_names" + 768 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 776 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 776 &&? G "g_names" + 776 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1684300152 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 119 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 49 ;;
     "$a" ::= G "g_names" + 784 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 784 &&? G "g_names" + 784 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 792 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 792 &&? G "g_names" + 792 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [7] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1684300152 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 30564 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 50 ;;
     "$a" ::= G "g_names" + 800 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 800 &&? G "g_names" + 800 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 808 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 808 &&? G "g_names" + 808 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 28010 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 112 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 51 ;;
     "$a" ::= G "g_names" + 816 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 816 &&? G "g_names" + 816 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 824 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 824 &&? G "g_names" + 824 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 25962 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 113 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 52 ;;
     "$a" ::= G "g_names" + 832 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 832 &&? G "g_names" + 832 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 840 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 840 &&? G "g_names" + 840 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 26474 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 53 ;;
     "$a" ::= G "g_names" + 848 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 848 &&? G "g_names" + 848 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 856 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 856 &&? G "g_names" + 856 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 26474 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 54 ;;
     "$a" ::= G "g_names" + 864 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 864 &&? G "g_names" + 864 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 872 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 872 &&? G "g_names" + 872 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1952805738 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 55 ;;
     "$a" ::= G "g_names" + 880 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 880 &&? G "g_names" + 880 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 888 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 888 &&? G "g_names" + 888 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 28266 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 56 ;;
     "$a" ::= G "g_names" + 896 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 896 &&? G "g_names" + 896 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 904 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 904 &&? G "g_names" + 904 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1952936810 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 57 ;;
     "$a" ::= G "g_names" + 912 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 912 &&? G "g_names" + 912 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 920 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 920 &&? G "g_names" + 920 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1701278570 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 58 ;;
     "$a" ::= G "g_names" + 928 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 928 &&? G "g_names" + 928 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 936 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 936 &&? G "g_names" + 936 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1819042147 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 59 ;;
     "$a" ::= G "g_names" + 944 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 944 &&? G "g_names" + 944 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 952 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 952 &&? G "g_names" + 952 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1819042147 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 120 ;;
      "$a" ::= G "g_t" + 4 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 4 &&? G "g_t" + 4 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 60 ;;
     "$a" ::= G "g_names" + 960 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 960 &&? G "g_names" + 960 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 968 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 968 &&? G "g_names" + 968 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1953069157 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 61 ;;
     "$a" ::= G "g_names" + 976 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 976 &&? G "g_names" + 976 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 984 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 984 &&? G "g_names" + 984 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 27754 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 62 ;;
     "$a" ::= G "g_names" + 992 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 992 &&? G "g_names" + 992 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 1000 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1000 &&? G "g_names" + 1000 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 27754 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 63 ;;
     "$a" ::= G "g_names" + 1008 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1008 &&? G "g_names" + 1008 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 1016 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1016 &&? G "g_names" + 1016 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1953264490 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_names" + 1024 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1024 &&? G "g_names" + 1024 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 1032 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1032 &&? G "g_names" + 1032 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [5] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 1701606250 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 4 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 65 ;;
     "$a" ::= G "g_names" + 1040 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1040 &&? G "g_names" + 1040 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 1048 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1048 &&? G "g_names" + 1048 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 25970 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 66 ;;
     "$a" ::= G "g_names" + 1056 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1056 &&? G "g_names" + 1056 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 1064 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1064 &&? G "g_names" + 1064 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 24948 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 120 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 67 ;;
     "$a" ::= G "g_names" + 1072 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1072 &&? G "g_names" + 1072 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 1080 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1080 &&? G "g_names" + 1080 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (CALL "galloc" [4] ;;
     (G "g_t" ::= G "ret_galloc" + 0 ;;
      G "g_t$b" ::= G "ret_galloc$b" ;;
      G "g_t$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 30836 ;;
      "$a" ::= G "g_t" + 0 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 0 &&? G "g_t" + 0 + 2 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 97 ;;
      "$a" ::= G "g_t" + 2 ;;
      ASSERT (G "g_t$b" <=? G "g_t" + 2 &&? G "g_t" + 2 + 1 <=? G "g_t$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= 68 ;;
     "$a" ::= G "g_names" + 1088 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1088 &&? G "g_names" + 1088 + 4 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= G "g_t" ;;
     "$a" ::= G "g_names" + 1096 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 1096 &&? G "g_names" + 1096 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_t$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [44] ;;
   (G "g_rn" ::= G "ret_galloc" + 0 ;;
    G "g_rn$b" ::= G "ret_galloc$b" ;;
    G "g_rn$e" ::= G "ret_galloc$e") ;;
   ((("$v" ::= 12402 ;;
      "$a" ::= G "g_rn" + 0 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 0 &&? G "g_rn" + 0 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 12658 ;;
      "$a" ::= G "g_rn" + 4 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 4 &&? G "g_rn" + 4 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 12914 ;;
      "$a" ::= G "g_rn" + 8 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 8 &&? G "g_rn" + 8 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 13170 ;;
      "$a" ::= G "g_rn" + 12 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 12 &&? G "g_rn" + 12 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 13426 ;;
      "$a" ::= G "g_rn" + 16 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 16 &&? G "g_rn" + 16 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 13682 ;;
      "$a" ::= G "g_rn" + 20 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 20 &&? G "g_rn" + 20 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 13938 ;;
      "$a" ::= G "g_rn" + 24 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 24 &&? G "g_rn" + 24 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 14194 ;;
      "$a" ::= G "g_rn" + 28 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 28 &&? G "g_rn" + 28 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 14450 ;;
      "$a" ::= G "g_rn" + 32 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 32 &&? G "g_rn" + 32 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 14706 ;;
      "$a" ::= G "g_rn" + 36 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 36 &&? G "g_rn" + 36 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     SKIP) ;;
    (("$v" ::= 12658 ;;
      "$a" ::= G "g_rn" + 40 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 40 &&? G "g_rn" + 40 + 2 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 48 ;;
      "$a" ::= G "g_rn" + 42 ;;
      ASSERT (G "g_rn$b" <=? G "g_rn" + 42 &&? G "g_rn" + 42 + 1 <=? G "g_rn$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [3] ;;
    (G "g_ld" ::= G "ret_galloc" + 0 ;;
     G "g_ld$b" ::= G "ret_galloc$b" ;;
     G "g_ld$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 25708 ;;
     "$a" ::= G "g_ld" + 0 ;;
     ASSERT (G "g_ld$b" <=? G "g_ld" + 0 &&? G "g_ld" + 0 + 2 <=? G "g_ld$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [4] ;;
    (G "g_ldx" ::= G "ret_galloc" + 0 ;;
     G "g_ldx$b" ::= G "ret_galloc$b" ;;
     G "g_ldx$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 25708 ;;
     "$a" ::= G "g_ldx" + 0 ;;
     ASSERT (G "g_ldx$b" <=? G "g_ldx" + 0 &&? G "g_ldx" + 0 + 2 <=? G "g_ldx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 120 ;;
     "$a" ::= G "g_ldx" + 2 ;;
     ASSERT (G "g_ldx$b" <=? G "g_ldx" + 2 &&? G "g_ldx" + 2 + 1 <=? G "g_ldx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [3] ;;
    (G "g_st" ::= G "ret_galloc" + 0 ;;
     G "g_st$b" ::= G "ret_galloc$b" ;;
     G "g_st$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 29811 ;;
     "$a" ::= G "g_st" + 0 ;;
     ASSERT (G "g_st$b" <=? G "g_st" + 0 &&? G "g_st" + 0 + 2 <=? G "g_st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [4] ;;
    (G "g_stx" ::= G "ret_galloc" + 0 ;;
     G "g_stx$b" ::= G "ret_galloc$b" ;;
     G "g_stx$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 29811 ;;
     "$a" ::= G "g_stx" + 0 ;;
     ASSERT (G "g_stx$b" <=? G "g_stx" + 0 &&? G "g_stx" + 0 + 2 <=? G "g_stx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 120 ;;
     "$a" ::= G "g_stx" + 2 ;;
     ASSERT (G "g_stx$b" <=? G "g_stx" + 2 &&? G "g_stx" + 2 + 1 <=? G "g_stx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [2] ;;
    (G "g_ra" ::= G "ret_galloc" + 0 ;;
     G "g_ra$b" ::= G "ret_galloc$b" ;;
     G "g_ra$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 97 ;;
     "$a" ::= G "g_ra" + 0 ;;
     ASSERT (G "g_ra$b" <=? G "g_ra" + 0 &&? G "g_ra" + 0 + 1 <=? G "g_ra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [2] ;;
   (G "g_rx" ::= G "ret_galloc" + 0 ;;
    G "g_rx$b" ::= G "ret_galloc$b" ;;
    G "g_rx$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 120 ;;
    "$a" ::= G "g_rx" + 0 ;;
    ASSERT (G "g_rx$b" <=? G "g_rx" + 0 &&? G "g_rx" + 0 + 1 <=? G "g_rx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" <? 1) (
    G "h_empty" ::= 1) (
    (("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      G "h_sel" ::= A "mem" (V "$a") + 256 * 0) ;;
     G "h_det" ::= G "h_sel" / 4 % 2 ;;
     G "h_mode" ::= G "h_sel" % 2 + G "h_sel" / 2 % 2 * 2147483648 ;;
     (CALL "calloc" [1, 184] ;;
      (G "h_h" ::= G "ret_calloc" + 0 ;;
       G "h_h$b" ::= G "ret_calloc$b" ;;
       G "h_h$e" ::= G "ret_calloc$e") ;;
      ("$v" ::= G "h_mode" ;;
       "$a" ::= G "h_h" + 4 ;;
       ASSERT (G "h_h$b" <=? G "h_h" + 4 &&? G "h_h" + 4 + 4 <=? G "h_h$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      IF (G "h_det" ==? 1) (
        "$v" ::= 3 ;;
        "$a" ::= G "h_h" + 96 ;;
        ASSERT (G "h_h$b" <=? G "h_h" + 96 &&? G "h_h" + 96 + 4 <=? G "h_h$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) (
        "$v" ::= 0 ;;
        "$a" ::= G "h_h" + 96 ;;
        ASSERT (G "h_h$b" <=? G "h_h" + 96 &&? G "h_h" + 96 + 4 <=? G "h_h$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP)) ;;
     CALL "malloc" [960] ;;
     (G "h_r" ::= G "ret_malloc" + 0 ;;
      G "h_r$b" ::= G "ret_malloc$b" ;;
      G "h_r$e" ::= G "ret_malloc$e") ;;
     (CALL "calloc" [1, 248] ;;
      (G "h_o" ::= G "ret_calloc" + 0 ;;
       G "h_o$b" ::= G "ret_calloc$b" ;;
       G "h_o$e" ::= G "ret_calloc$e") ;;
      WHEN (G "h_det" ==? 1) (
        CALL "malloc" [1864] ;;
        (G "h_x" ::= G "ret_malloc" + 0 ;;
         G "h_x$b" ::= G "ret_malloc$b" ;;
         G "h_x$e" ::= G "ret_malloc$e") ;;
        "$v" ::= G "h_x" ;;
        "$a" ::= G "h_o" + 240 ;;
        ASSERT (G "h_o$b" <=? G "h_o" + 240 &&? G "h_o" + 240 + 8 <=? G "h_o$e") ;;
        "mbase"⟦V "$a"⟧ ::= G "h_x$b" ;;
        "mend"⟦V "$a"⟧ ::= G "h_x$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP)) ;;
     CALL "malloc" [2] ;;
     G "h_sz" ::= G "ret_malloc" + 0 ;;
     G "h_sz$b" ::= G "ret_malloc$b" ;;
     G "h_sz$e" ::= G "ret_malloc$e") ;;
    G "h_off" ::= 1 ;;
    G "h_cnt" ::= 0 ;;
    G "h_go" ::= 1 ;;
    WHILE (G "h_go" ==? 1 &&? G "h_off" <? G "$n" &&? G "h_cnt" <? 8) (
      CALL "rec_reset" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
      ("$v" ::= G "h_o" ;;
       "$a" ::= G "h_r" + 784 ;;
       ASSERT (G "h_r$b" <=? G "h_r" + 784 &&? G "h_r" + 784 + 8 <=? G "h_r$e") ;;
       "mbase"⟦V "$a"⟧ ::= G "h_o$b" ;;
       "mend"⟦V "$a"⟧ ::= G "h_o$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$v" ::= G "h_h" ;;
       "$a" ::= G "h_r" + 800 ;;
       ASSERT (G "h_r$b" <=? G "h_r" + 800 &&? G "h_r" + 800 + 8 <=? G "h_r$e") ;;
       "mbase"⟦V "$a"⟧ ::= G "h_h$b" ;;
       "mend"⟦V "$a"⟧ ::= G "h_h$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$v" ::= G "h_off" - 1 ;;
       "$a" ::= G "h_r" + 792 ;;
       ASSERT (G "h_r$b" <=? G "h_r" + 792 &&? G "h_r" + 792 + 8 <=? G "h_r$e") ;;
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
       "$a" ::= G "h_sz" + 0 ;;
       ASSERT (G "h_sz$b" <=? G "h_sz" + 0 &&? G "h_sz" + 0 + 2 <=? G "h_sz$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      CALL "pf_decode" [(G "h_h" + 0 : Expr), (G "h_h$b" : Expr), (G "h_h$e" : Expr), (G "$in" + G "h_off" : Expr), (G "$in$b" : Expr), (G "$in$e" : Expr), (G "$n" - G "h_off" : Expr), (G "h_r" + 0 : Expr), (G "h_r$b" : Expr), (G "h_r$e" : Expr), (G "h_sz" + 0 : Expr), (G "h_sz$b" : Expr), (G "h_sz$e" : Expr), (G "h_off" - 1 : Expr), (0 : Expr), (0 : Expr), (0 : Expr)] ;;
      WHEN (G "h_nl" <? 2048) (
        ("$v" ::= BV.cast 64 (G "ret_pf_decode") ;;
         "$a" ::= G "h_log" + 8 * G "h_nl" ;;
         ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        G "h_nl" ::= G "h_nl" + 1) ;;
      IF (G "ret_pf_decode" ==? 0) (
        G "h_go" ::= 0) (
        ("$a" ::= G "h_sz" + 0 ;;
         ASSERT (G "h_sz$b" <=? G "h_sz" + 0 &&? G "h_sz" + 0 + 2 <=? G "h_sz$e") ;;
         G "h_s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        WHEN (G "h_nl" <? 2048) (
          ("$v" ::= BV.cast 64 (G "h_s") ;;
           "$a" ::= G "h_log" + 8 * G "h_nl" ;;
           ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          G "h_nl" ::= G "h_nl" + 1) ;;
        ("$a" ::= G "h_r" + 8 ;;
         ASSERT (G "h_r$b" <=? G "h_r" + 8 &&? G "h_r" + 8 + 4 <=? G "h_r$e") ;;
         G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (G "h_nl" <? 2048) (
          ("$v" ::= BV.cast 64 (G "h_v") ;;
           "$a" ::= G "h_log" + 8 * G "h_nl" ;;
           ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          G "h_nl" ::= G "h_nl" + 1) ;;
        ((("$a" ::= G "h_r" + 4 ;;
           ASSERT (G "h_r$b" <=? G "h_r" + 4 &&? G "h_r" + 4 + 1 <=? G "h_r$e") ;;
           G "h_n" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (G "h_nl" <? 2048) (
            ("$v" ::= BV.cast 64 (G "h_n") ;;
             "$a" ::= G "h_log" + 8 * G "h_nl" ;;
             ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            G "h_nl" ::= G "h_nl" + 1) ;;
          G "h_i" ::= 0 ;;
          WHILE (G "h_i" <? G "h_n") (
            ("$a" ::= G "h_r" + (16 + 16 * G "h_i" + 4) ;;
             ASSERT (G "h_r$b" <=? G "h_r" + (16 + 16 * G "h_i" + 4) &&? G "h_r" + (16 + 16 * G "h_i" + 4) + 1 <=? G "h_r$e") ;;
             G "h_k" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (G "h_nl" <? 2048) (
              ("$v" ::= BV.cast 64 (G "h_k") ;;
               "$a" ::= G "h_log" + 8 * G "h_nl" ;;
               ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              G "h_nl" ::= G "h_nl" + 1) ;;
            IF (G "h_k" ==? 1) (
              "$a" ::= G "h_r" + (16 + 16 * G "h_i" + 8) ;;
              ASSERT (G "h_r$b" <=? G "h_r" + (16 + 16 * G "h_i" + 8) &&? G "h_r" + (16 + 16 * G "h_i" + 8) + 4 <=? G "h_r$e") ;;
              G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) (
              ("$a" ::= G "h_r" + (16 + 16 * G "h_i" + 8) ;;
               ASSERT (G "h_r$b" <=? G "h_r" + (16 + 16 * G "h_i" + 8) &&? G "h_r" + (16 + 16 * G "h_i" + 8) + 8 <=? G "h_r$e") ;;
               G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              WHEN (G "h_v" >=? 9223372036854775808) (
                G "h_v" ::= G "h_v" - 18446744073709551616)) ;;
            WHEN (G "h_nl" <? 2048) (
              ("$v" ::= BV.cast 64 (G "h_v") ;;
               "$a" ::= G "h_log" + 8 * G "h_nl" ;;
               ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              G "h_nl" ::= G "h_nl" + 1) ;;
            G "h_i" ::= G "h_i" + 1)) ;;
         ("$a" ::= G "h_r" + 8 ;;
          ASSERT (G "h_r$b" <=? G "h_r" + 8 &&? G "h_r" + 8 + 4 <=? G "h_r$e") ;;
          G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         CALL "pf_id" [G "h_h" + 0, G "h_h$b", G "h_h$e", G "h_o" + 0, G "h_o$b", G "h_o$e", G "h_v"] ;;
         ("$a" ::= G "h_o" + 0 ;;
          ASSERT (G "h_o$b" <=? G "h_o" + 0 &&? G "h_o" + 0 + 4 <=? G "h_o$e") ;;
          G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (G "h_nl" <? 2048) (
           ("$v" ::= BV.cast 64 (G "h_v") ;;
            "$a" ::= G "h_log" + 8 * G "h_nl" ;;
            ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
            "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
            "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
            "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
            SKIP) ;;
           G "h_nl" ::= G "h_nl" + 1) ;;
         WHEN (G "h_det" ==? 1) (
           ("$a" ::= G "h_x" + 40 ;;
            ASSERT (G "h_x$b" <=? G "h_x" + 40 &&? G "h_x" + 40 + 1 <=? G "h_x$e") ;;
            G "h_n" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (G "h_nl" <? 2048) (
             ("$v" ::= BV.cast 64 (G "h_n") ;;
              "$a" ::= G "h_log" + 8 * G "h_nl" ;;
              ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
             G "h_nl" ::= G "h_nl" + 1) ;;
           G "h_i" ::= 0 ;;
           WHILE (G "h_i" <? G "h_n" &&? G "h_i" <? 20) (
             ("$a" ::= G "h_x" + (0 + 2 * G "h_i") ;;
              ASSERT (G "h_x$b" <=? G "h_x" + (0 + 2 * G "h_i") &&? G "h_x" + (0 + 2 * G "h_i") + 2 <=? G "h_x$e") ;;
              G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             WHEN (G "h_nl" <? 2048) (
               ("$v" ::= BV.cast 64 (G "h_v") ;;
                "$a" ::= G "h_log" + 8 * G "h_nl" ;;
                ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               G "h_nl" ::= G "h_nl" + 1) ;;
             G "h_i" ::= G "h_i" + 1) ;;
           ("$a" ::= G "h_x" + 82 ;;
            ASSERT (G "h_x$b" <=? G "h_x" + 82 &&? G "h_x" + 82 + 1 <=? G "h_x$e") ;;
            G "h_n" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (G "h_nl" <? 2048) (
             ("$v" ::= BV.cast 64 (G "h_n") ;;
              "$a" ::= G "h_log" + 8 * G "h_nl" ;;
              ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
             G "h_nl" ::= G "h_nl" + 1) ;;
           G "h_i" ::= 0 ;;
           WHILE (G "h_i" <? G "h_n" &&? G "h_i" <? 20) (
             ("$a" ::= G "h_x" + (42 + 2 * G "h_i") ;;
              ASSERT (G "h_x$b" <=? G "h_x" + (42 + 2 * G "h_i") &&? G "h_x" + (42 + 2 * G "h_i") + 2 <=? G "h_x$e") ;;
              G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             WHEN (G "h_nl" <? 2048) (
               ("$v" ::= BV.cast 64 (G "h_v") ;;
                "$a" ::= G "h_log" + 8 * G "h_nl" ;;
                ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               G "h_nl" ::= G "h_nl" + 1) ;;
             G "h_i" ::= G "h_i" + 1) ;;
           ("$a" ::= G "h_x" + 91 ;;
            ASSERT (G "h_x$b" <=? G "h_x" + 91 &&? G "h_x" + 91 + 1 <=? G "h_x$e") ;;
            G "h_n" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (G "h_nl" <? 2048) (
             ("$v" ::= BV.cast 64 (G "h_n") ;;
              "$a" ::= G "h_log" + 8 * G "h_nl" ;;
              ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
             G "h_nl" ::= G "h_nl" + 1) ;;
           G "h_i" ::= 0 ;;
           WHILE (G "h_i" <? G "h_n" &&? G "h_i" <? 8) (
             ("$a" ::= G "h_x" + (83 + G "h_i") ;;
              ASSERT (G "h_x$b" <=? G "h_x" + (83 + G "h_i") &&? G "h_x" + (83 + G "h_i") + 1 <=? G "h_x$e") ;;
              G "h_v" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (G "h_nl" <? 2048) (
               ("$v" ::= BV.cast 64 (G "h_v") ;;
                "$a" ::= G "h_log" + 8 * G "h_nl" ;;
                ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               G "h_nl" ::= G "h_nl" + 1) ;;
             G "h_i" ::= G "h_i" + 1)) ;;
         CALL "malloc" [516] ;;
         (G "h_ss" ::= G "ret_malloc" + 0 ;;
          G "h_ss$b" ::= G "ret_malloc$b" ;;
          G "h_ss$e" ::= G "ret_malloc$e") ;;
         CALL "ss_init" [G "h_ss" + 0, G "h_ss$b", G "h_ss$e"] ;;
         CALL "pf_print" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_ss" + 0, G "h_ss$b", G "h_ss$e", 0, 0, 0] ;;
         ("$a" ::= G "h_r" + 0 ;;
          ASSERT (G "h_r$b" <=? G "h_r" + 0 &&? G "h_r" + 0 + 4 <=? G "h_r$e") ;;
          G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (G "h_nl" <? 2048) (
           ("$v" ::= BV.cast 64 (G "h_v") ;;
            "$a" ::= G "h_log" + 8 * G "h_nl" ;;
            ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
            "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
            "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
            "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
            SKIP) ;;
           G "h_nl" ::= G "h_nl" + 1) ;;
         (WHEN (G "h_nl" <? 2048) (
            ("$v" ::= BV.cast 64 (Expr.lit (-4611686018427387904)) ;;
             "$a" ::= G "h_log" + 8 * G "h_nl" ;;
             ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            G "h_nl" ::= G "h_nl" + 1) ;;
          WHEN (G "h_nl" <? 2048) (
            ("$v" ::= BV.cast 64 (G "h_ss") ;;
             "$a" ::= G "h_log" + 8 * G "h_nl" ;;
             ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            G "h_nl" ::= G "h_nl" + 1)) ;;
         WHEN (G "h_det" ==? 1) (
           CALL "malloc" [128] ;;
           (G "h_rd" ::= G "ret_malloc" + 0 ;;
            G "h_rd$b" ::= G "ret_malloc$b" ;;
            G "h_rd$e" ::= G "ret_malloc$e") ;;
           CALL "malloc" [128] ;;
           (G "h_wr" ::= G "ret_malloc" + 0 ;;
            G "h_wr$b" ::= G "ret_malloc$b" ;;
            G "h_wr$e" ::= G "ret_malloc$e") ;;
           CALL "malloc" [1] ;;
           (G "h_nrd" ::= G "ret_malloc" + 0 ;;
            G "h_nrd$b" ::= G "ret_malloc$b" ;;
            G "h_nrd$e" ::= G "ret_malloc$e") ;;
           CALL "malloc" [1] ;;
           (G "h_nwr" ::= G "ret_malloc" + 0 ;;
            G "h_nwr$b" ::= G "ret_malloc$b" ;;
            G "h_nwr$e" ::= G "ret_malloc$e") ;;
           CALL "pf_rlist" [G "h_o" + 0, G "h_o$b", G "h_o$e", G "h_rd" + 0, G "h_rd$b", G "h_rd$e", G "h_nrd" + 0, G "h_nrd$b", G "h_nrd$e", G "h_wr" + 0, G "h_wr$b", G "h_wr$e", G "h_nwr" + 0, G "h_nwr$b", G "h_nwr$e"] ;;
           (("$a" ::= G "h_nrd" + 0 ;;
             ASSERT (G "h_nrd$b" <=? G "h_nrd" + 0 &&? G "h_nrd" + 0 + 1 <=? G "h_nrd$e") ;;
             G "h_k" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (G "h_nl" <? 2048) (
              ("$v" ::= BV.cast 64 (G "h_k") ;;
               "$a" ::= G "h_log" + 8 * G "h_nl" ;;
               ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              G "h_nl" ::= G "h_nl" + 1) ;;
            G "h_i" ::= 0 ;;
            WHILE (G "h_i" <? G "h_k") (
              ("$a" ::= G "h_rd" + 2 * G "h_i" ;;
               ASSERT (G "h_rd$b" <=? G "h_rd" + 2 * G "h_i" &&? G "h_rd" + 2 * G "h_i" + 2 <=? G "h_rd$e") ;;
               G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              WHEN (G "h_nl" <? 2048) (
                ("$v" ::= BV.cast 64 (G "h_v") ;;
                 "$a" ::= G "h_log" + 8 * G "h_nl" ;;
                 ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                 "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                 "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                 "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                 "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                 "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                 SKIP) ;;
                G "h_nl" ::= G "h_nl" + 1) ;;
              G "h_i" ::= G "h_i" + 1)) ;;
           ("$a" ::= G "h_nwr" + 0 ;;
            ASSERT (G "h_nwr$b" <=? G "h_nwr" + 0 &&? G "h_nwr" + 0 + 1 <=? G "h_nwr$e") ;;
            G "h_k" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (G "h_nl" <? 2048) (
             ("$v" ::= BV.cast 64 (G "h_k") ;;
              "$a" ::= G "h_log" + 8 * G "h_nl" ;;
              ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
             G "h_nl" ::= G "h_nl" + 1) ;;
           G "h_i" ::= 0 ;;
           WHILE (G "h_i" <? G "h_k") (
             ("$a" ::= G "h_wr" + 2 * G "h_i" ;;
              ASSERT (G "h_wr$b" <=? G "h_wr" + 2 * G "h_i" &&? G "h_wr" + 2 * G "h_i" + 2 <=? G "h_wr$e") ;;
              G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             WHEN (G "h_nl" <? 2048) (
               ("$v" ::= BV.cast 64 (G "h_v") ;;
                "$a" ::= G "h_log" + 8 * G "h_nl" ;;
                ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               G "h_nl" ::= G "h_nl" + 1) ;;
             G "h_i" ::= G "h_i" + 1))) ;;
        G "h_off" ::= G "h_off" + G "h_s" ;;
        G "h_cnt" ::= G "h_cnt" + 1)))

def rec_resetBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + (16 + 4) ;;
   ASSERT (V "r$b" <=? V "r" + (16 + 4) &&? V "r" + (16 + 4) + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + (16 + 8) ;;
   ASSERT (V "r$b" <=? V "r" + (16 + 8) &&? V "r" + (16 + 8) + 8 <=? V "r$e") ;;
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
   "$a" ::= V "r" + 8 ;;
   ASSERT (V "r$b" <=? V "r" + 8 &&? V "r" + 8 + 4 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 0 ;;
   ASSERT (V "r$b" <=? V "r" + 0 &&? V "r" + 0 + 4 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 5 ;;
   ASSERT (V "r$b" <=? V "r" + 5 &&? V "r" + 5 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 6 ;;
   ASSERT (V "r$b" <=? V "r" + 6 &&? V "r" + 6 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 821 ;;
   ASSERT (V "r$b" <=? V "r" + 821 &&? V "r" + 821 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 870 ;;
   ASSERT (V "r$b" <=? V "r" + 870 &&? V "r" + 870 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 871 ;;
   ASSERT (V "r$b" <=? V "r" + 871 &&? V "r" + 871 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 872 ;;
   ASSERT (V "r$b" <=? V "r" + 872 &&? V "r" + 872 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 912 ;;
   ASSERT (V "r$b" <=? V "r" + 912 &&? V "r" + 912 + 4 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 952 ;;
   ASSERT (V "r$b" <=? V "r" + 952 &&? V "r" + 952 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 48) (
    ("$a" ::= V "r" + 822 ;;
     "$v" ::= 48 ;;
     ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$v" ::= 255 ;;
     "$a" ::= V "q" + V "i" ;;
     ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "i" ::= V "i" + 1)

def rec_emptyBody : Cmd :=
  "$v" ::= 0 ;;
  "$a" ::= V "r" + 4 ;;
  ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def rec_set_codeBody : Cmd :=
  "$v" ::= V "v" ;;
  "$a" ::= V "r" + 8 ;;
  ASSERT (V "r$b" <=? V "r" + 8 &&? V "r" + 8 + 4 <=? V "r$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def rec_codeBody : Cmd :=
  ("$a" ::= V "r" + 8 ;;
   ASSERT (V "r$b" <=? V "r" + 8 &&? V "r" + 8 + 4 <=? V "r$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  G "ret_rec_code" ::= V "v" ;;
  RET

def emit_rBody : Cmd :=
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("o" ::= V "q" + 16 * V "n" ;;
   "o$b" ::= V "q$b" ;;
   "o$e" ::= V "q$e") ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.add 8 (V "n") 1 ;;
   "$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "o" + 0 ;;
   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "o" + 4 ;;
   ASSERT (V "o$b" <=? V "o" + 4 &&? V "o" + 4 + 1 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "o" + 8 ;;
  ASSERT (V "o$b" <=? V "o" + 8 &&? V "o" + 8 + 4 <=? V "o$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def emit_kBody : Cmd :=
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "n" >=? 48) STOP ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("o" ::= V "q" + 16 * V "n" ;;
   "o$b" ::= V "q$b" ;;
   "o$e" ::= V "q$e") ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.add 8 (V "n") 1 ;;
   "$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "o" + 0 ;;
   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "o" + 4 ;;
   ASSERT (V "o$b" <=? V "o" + 4 &&? V "o" + 4 + 1 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "o" + 8 ;;
  ASSERT (V "o$b" <=? V "o" + 8 &&? V "o" + 8 + 8 <=? V "o$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def name_ofBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "map" + 16 * V "i" ;;
     ASSERT (V "map$b" <=? V "map" + 16 * V "i" &&? V "map" + 16 * V "i" + 4 <=? V "map$e") ;;
     "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "v" ==? V "id") (
      ("$a" ::= V "map" + (16 * V "i" + 8) ;;
       ASSERT (V "map$b" <=? V "map" + (16 * V "i" + 8) &&? V "map" + (16 * V "i" + 8) + 8 <=? V "map$e") ;;
       G "ret_name_of" ::= A "mem" (V "$a") ;;
       G "ret_name_of$b" ::= A "mbase" (V "$a") ;;
       G "ret_name_of$e" ::= A "mend" (V "$a")) ;;
      RET) ;;
    "i" ::= V "i" + 1) ;;
  G "ret_name_of" ::= 0 ;;
  G "ret_name_of$b" ::= 0 ;;
  G "ret_name_of$e" ::= 0

def rec_set_pubBody : Cmd :=
  "$v" ::= V "v" ;;
  "$a" ::= V "r" + 0 ;;
  ASSERT (V "r$b" <=? V "r" + 0 &&? V "r" + 0 + 4 <=? V "r$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def rec_argBody : Cmd :=
  WHEN (V "i" >=? 48) STOP ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("q" ::= V "q" + 16 * V "i" ;;
   "q$b" ::= V "q$b" ;;
   "q$e" ::= V "q$e") ;;
  (G "ret_rec_arg" ::= V "q" + 0 ;;
   G "ret_rec_arg$b" ::= V "q$b" ;;
   G "ret_rec_arg$e" ::= V "q$e") ;;
  RET

def rec_nargsBody : Cmd :=
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_rec_nargs" ::= V "v" ;;
  RET

def arg_is_rBody : Cmd :=
  ("$a" ::= V "a" + 4 ;;
   ASSERT (V "a$b" <=? V "a" + 4 &&? V "a" + 4 + 1 <=? V "a$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "v" ==? 1) (
    G "ret_arg_is_r" ::= 1 ;;
    RET) (
    G "ret_arg_is_r" ::= 0 ;;
    RET)

def arg_is_kBody : Cmd :=
  ("$a" ::= V "a" + 4 ;;
   ASSERT (V "a$b" <=? V "a" + 4 &&? V "a" + 4 + 1 <=? V "a$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "v" ==? 2) (
    G "ret_arg_is_k" ::= 1 ;;
    RET) (
    G "ret_arg_is_k" ::= 0 ;;
    RET)

def arg_rBody : Cmd :=
  ("$a" ::= V "a" + 8 ;;
   ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 4 <=? V "a$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  G "ret_arg_r" ::= V "v" ;;
  RET

def arg_kBody : Cmd :=
  (("$a" ::= V "a" + 8 ;;
    ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "v" >=? 9223372036854775808) ("v" ::= V "v" - 18446744073709551616)) ;;
  G "ret_arg_k" ::= V "v" ;;
  RET

def ss_initBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "ss" + 512 ;;
   ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "ss" + 0 ;;
  ASSERT (V "ss$b" <=? V "ss" + 0 &&? V "ss" + 0 + 1 <=? V "ss$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def fmt_beginBody : Cmd :=
  (("$a" ::= V "ss" + 512 ;;
    ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
    "ix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ix" >=? 2147483648) ("ix" ::= V "ix" - 4294967296)) ;;
  G "f_room" ::= BV.sub 64 512 (V "ix" + 1) ;;
  (("$a" ::= V "ss" + 512 ;;
    ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
    "ix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ix" >=? 2147483648) ("ix" ::= V "ix" - 4294967296)) ;;
  ("$a" ::= V "ss" + 0 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "ss$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "ss$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  (G "f_dst" ::= V "q" + V "ix" ;;
   G "f_dst$b" ::= V "q$b" ;;
   G "f_dst$e" ::= V "q$e") ;;
  G "f_cnt" ::= 0

def fmt_charBody : Cmd :=
  WHEN (G "f_room" >? 0 &&? G "f_cnt" <? G "f_room" - 1) (
    "$v" ::= V "c" ;;
    "$a" ::= G "f_dst" + G "f_cnt" ;;
    ASSERT (G "f_dst$b" <=? G "f_dst" + G "f_cnt" &&? G "f_dst" + G "f_cnt" + 1 <=? G "f_dst$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  G "f_cnt" ::= G "f_cnt" + 1

def fmt_endBody : Cmd :=
  WHEN (G "f_room" >? 0) (
    IF (G "f_cnt" <? G "f_room" - 1) (
      "$v" ::= 0 ;;
      "$a" ::= G "f_dst" + G "f_cnt" ;;
      ASSERT (G "f_dst$b" <=? G "f_dst" + G "f_cnt" &&? G "f_dst" + G "f_cnt" + 1 <=? G "f_dst$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      "$v" ::= 0 ;;
      "$a" ::= G "f_dst" + (G "f_room" - 1) ;;
      ASSERT (G "f_dst$b" <=? G "f_dst" + (G "f_room" - 1) &&? G "f_dst" + (G "f_room" - 1) + 1 <=? G "f_dst$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP)) ;;
  (("$a" ::= V "ss" + 512 ;;
    ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
    "ix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ix" >=? 2147483648) ("ix" ::= V "ix" - 4294967296)) ;;
  WHEN (V "ix" + G "f_cnt" + 1 >? 512) RET ;;
  (("$a" ::= V "ss" + 512 ;;
    ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
    "ix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ix" >=? 2147483648) ("ix" ::= V "ix" - 4294967296)) ;;
  "$v" ::= V "ix" + G "f_cnt" ;;
  "$a" ::= V "ss" + 512 ;;
  ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def fmt_strBody : Cmd :=
  "i" ::= 0 ;;
  ("$a" ::= V "s" + V "i" ;;
   ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "c" !=? 0) (
    CALL "fmt_char" [V "c"] ;;
    "i" ::= V "i" + 1 ;;
    "$a" ::= V "s" + V "i" ;;
    ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0)

def fmt_numBody : Cmd :=
  "nd" ::= 1 ;;
  "p" ::= 1 ;;
  WHILE (V "b" <=? V "v" / V "p") (
    "p" ::= V "p" * V "b" ;;
    "nd" ::= V "nd" + 1) ;;
  WHILE (V "nd" <? V "w") (
    CALL "fmt_char" [V "pad"] ;;
    "w" ::= V "w" - 1) ;;
  WHILE (V "p" >? 0) (
    "d" ::= V "v" / V "p" % V "b" ;;
    IF (V "d" <? 10) (CALL "fmt_char" [48 + V "d"]) (CALL "fmt_char" [87 + V "d"]) ;;
    "p" ::= V "p" / V "b")

def in16Body : Cmd :=
  ("$a" ::= V "h" + 4 ;;
   ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
   "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "m") 2147483648 !=? 0) (
    ("$a" ::= V "code" + 0 ;;
     ASSERT (V "code$b" <=? V "code" + 0 &&? V "code" + 0 + 1 <=? V "code$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "code" + 1 ;;
     ASSERT (V "code$b" <=? V "code" + 1 &&? V "code" + 1 + 1 <=? V "code$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "ret_in16" ::= BV.bor 32 (BV.shl 32 (V "a") 8) (V "b") ;;
    RET) (
    ("$a" ::= V "code" + 1 ;;
     ASSERT (V "code$b" <=? V "code" + 1 &&? V "code" + 1 + 1 <=? V "code$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "code" + 0 ;;
     ASSERT (V "code$b" <=? V "code" + 0 &&? V "code" + 0 + 1 <=? V "code$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "ret_in16" ::= BV.bor 32 (BV.shl 32 (V "a") 8) (V "b") ;;
    RET)

def in32Body : Cmd :=
  ("$a" ::= V "h" + 4 ;;
   ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
   "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "m") 2147483648 !=? 0) (
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e"] ;;
    "a" ::= G "ret_in16" ;;
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 2, V "code$b", V "code$e"] ;;
    "b" ::= G "ret_in16" ;;
    G "ret_in32" ::= BV.bor 32 (BV.shl 32 (V "a") 16) (V "b") ;;
    RET) (
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 2, V "code$b", V "code$e"] ;;
    "a" ::= G "ret_in16" ;;
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e"] ;;
    "b" ::= G "ret_in16" ;;
    G "ret_in32" ::= BV.bor 32 (BV.shl 32 (V "a") 16) (V "b") ;;
    RET)

def unit_makeBody : Cmd :=
  WHEN (V "n" <? 8) (
    (G "ret_unit_make" ::= 0 ;;
     G "ret_unit_make$b" ::= 0 ;;
     G "ret_unit_make$e" ::= 0) ;;
    RET) ;;
  CALL "malloc" [24] ;;
  ("u" ::= G "ret_malloc" + 0 ;;
   "u$b" ::= G "ret_malloc$b" ;;
   "u$e" ::= G "ret_malloc$e") ;;
  WHEN (V "u" ==? 0) (
    (G "ret_unit_make" ::= 0 ;;
     G "ret_unit_make$b" ::= 0 ;;
     G "ret_unit_make$e" ::= 0) ;;
    RET) ;;
  ("$v" ::= 8 ;;
   "$a" ::= V "u" + 22 ;;
   ASSERT (V "u$b" <=? V "u" + 22 &&? V "u" + 22 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_unit_make" ::= V "u" + 0 ;;
   G "ret_unit_make$b" ::= V "u$b" ;;
   G "ret_unit_make$e" ::= V "u$e") ;;
  RET

def take_classicBody : Cmd :=
  CALL "unit_make" [V "n"] ;;
  ("u" ::= G "ret_unit_make" + 0 ;;
   "u$b" ::= G "ret_unit_make$b" ;;
   "u$e" ::= G "ret_unit_make$e") ;;
  WHEN (V "u" ==? 0) (
    (G "ret_take_classic" ::= 0 ;;
     G "ret_take_classic$b" ::= 0 ;;
     G "ret_take_classic$e" ::= 0) ;;
    RET) ;;
  CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e"] ;;
  ("$v" ::= G "ret_in16" ;;
   "$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "code" + 2 ;;
   ASSERT (V "code$b" <=? V "code" + 2 &&? V "code" + 2 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "u" + 16 ;;
   ASSERT (V "u$b" <=? V "u" + 16 &&? V "u" + 16 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "code" + 3 ;;
   ASSERT (V "code$b" <=? V "code" + 3 &&? V "code" + 3 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "u" + 17 ;;
   ASSERT (V "u$b" <=? V "u" + 17 &&? V "u" + 17 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  CALL "in32" [V "h" + 0, V "h$b", V "h$e", V "code" + 4, V "code$b", V "code$e"] ;;
  ("$v" ::= G "ret_in32" ;;
   "$a" ::= V "u" + 8 ;;
   ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_take_classic" ::= V "u" + 0 ;;
   G "ret_take_classic$b" ::= V "u$b" ;;
   G "ret_take_classic$e" ::= V "u$e") ;;
  RET

def take_wideBody : Cmd :=
  CALL "unit_make" [V "n"] ;;
  ("u" ::= G "ret_unit_make" + 0 ;;
   "u$b" ::= G "ret_unit_make$b" ;;
   "u$e" ::= G "ret_unit_make$e") ;;
  WHEN (V "u" ==? 0) (
    (G "ret_take_wide" ::= 0 ;;
     G "ret_take_wide$b" ::= 0 ;;
     G "ret_take_wide$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "code" + 0 ;;
   ASSERT (V "code$b" <=? V "code" + 0 &&? V "code" + 0 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "code" + 1 ;;
   ASSERT (V "code$b" <=? V "code" + 1 &&? V "code" + 1 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.band 32 (V "c") 15 ;;
   "$a" ::= V "u" + 18 ;;
   ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "code" + 1 ;;
   ASSERT (V "code$b" <=? V "code" + 1 &&? V "code" + 1 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.lshr 32 (BV.band 32 (V "c") 240) 4 ;;
   "$a" ::= V "u" + 19 ;;
   ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (V "op" ==? 24) (
    WHEN (V "n" <? 16) (
      CALL "free" [V "u" + 0, V "u$b", V "u$e"] ;;
      (G "ret_take_wide" ::= 0 ;;
       G "ret_take_wide$b" ::= 0 ;;
       G "ret_take_wide$e" ::= 0) ;;
      RET) ;;
    CALL "in32" [V "h" + 0, V "h$b", V "h$e", V "code" + 4, V "code$b", V "code$e"] ;;
    "lo" ::= G "ret_in32" ;;
    CALL "in32" [V "h" + 0, V "h$b", V "h$e", V "code" + 12, V "code$b", V "code$e"] ;;
    ("$v" ::= BV.bor 64 (V "lo") (BV.shl 64 (G "ret_in32") 32) ;;
     "$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "$v" ::= 16 ;;
    "$a" ::= V "u" + 22 ;;
    ASSERT (V "u$b" <=? V "u" + 22 &&? V "u" + 22 + 1 <=? V "u$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) (
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 2, V "code$b", V "code$e"] ;;
    ("$v" ::= G "ret_in16" ;;
     "$a" ::= V "u" + 20 ;;
     ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    CALL "in32" [V "h" + 0, V "h$b", V "h$e", V "code" + 4, V "code$b", V "code$e"] ;;
    "$v" ::= G "ret_in32" ;;
    "$a" ::= V "u" + 8 ;;
    ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  (G "ret_take_wide" ::= V "u" + 0 ;;
   G "ret_take_wide$b" ::= V "u$b" ;;
   G "ret_take_wide$e" ::= V "u$e") ;;
  RET

def dec_loadBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 24 ==? 24) (
      G "ret_dec_load" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 24 ==? 16 ||? BV.band 32 (V "op") 24 ==? 8) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (BV.band 32 (V "op") 7 !=? 0) (
        G "ret_dec_load" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (BV.band 32 (V "op") 224 ==? 32) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_load" ::= 1 ;;
        RET) (
        ("$a" ::= V "u" + 0 ;;
         ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
         "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        WHEN (BV.band 32 (V "op") 224 ==? 64) (
          CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2] ;;
          ("$a" ::= V "u" + 8 ;;
           ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
          G "ret_dec_load" ::= 1 ;;
          RET)) ;;
      G "ret_dec_load" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "md" ::= BV.band 32 (V "op") 224 ;;
    IF (V "md" ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
      G "ret_dec_load" ::= 1 ;;
      RET) (
      IF (V "md" ==? 128) (
        G "ret_dec_load" ::= 1 ;;
        RET) (
        WHEN (V "md" ==? 96) (
          ("$a" ::= V "u" + 8 ;;
           ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
          G "ret_dec_load" ::= 1 ;;
          RET))) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 32 (V "op") 7 ==? 0) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (BV.band 32 (V "op") 224 ==? 32) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_load" ::= 1 ;;
        RET) (
        ("$a" ::= V "u" + 0 ;;
         ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
         "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        WHEN (BV.band 32 (V "op") 224 ==? 64) (
          CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2] ;;
          ("$a" ::= V "u" + 8 ;;
           ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
          G "ret_dec_load" ::= 1 ;;
          RET))) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (BV.band 32 (V "op") 224 ==? 160) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_load" ::= 1 ;;
        RET)) ;;
    G "ret_dec_load" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 7 ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "md" ::= BV.band 32 (V "op") 224 ;;
    IF (V "md" ==? 0) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "op" !=? 24) (
        G "ret_dec_load" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "u" + 18 ;;
       ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <? 13)) (
         G "ret_dec_load" ::= 0 ;;
         RET) ;;
       CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
      G "ret_dec_load" ::= 1 ;;
      RET) (
      IF (V "md" ==? 32) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_load" ::= 1 ;;
        RET) (
        WHEN (V "md" ==? 64) (
          ("$a" ::= V "u" + 19 ;;
           ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
             G "ret_dec_load" ::= 0 ;;
             RET) ;;
           CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
          ("$a" ::= V "u" + 8 ;;
           ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
          G "ret_dec_load" ::= 1 ;;
          RET))) ;;
    G "ret_dec_load" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 224 ==? 96) (
    ("$a" ::= V "u" + 18 ;;
     ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <? 13)) (
       G "ret_dec_load" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 19 ;;
     ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
       G "ret_dec_load" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 20 ;;
     ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
    G "ret_dec_load" ::= 1 ;;
    RET) ;;
  G "ret_dec_load" ::= 0 ;;
  RET

def dec_storeBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "op" !=? BV.bor 32 (BV.bor 32 (BV.band 32 (V "op") 7) 96) 0) (
      G "ret_dec_store" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
    G "ret_dec_store" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 224 ==? 192) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 7 !=? 3) (
      G "ret_dec_store" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 24 !=? 0 &&? BV.band 32 (V "op") 24 !=? 24) (
      G "ret_dec_store" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 18 ;;
     ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
       G "ret_dec_store" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 20 ;;
     ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
    ("$a" ::= V "u" + 19 ;;
     ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
       G "ret_dec_store" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    G "ret_dec_store" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 224 !=? 96) (
    G "ret_dec_store" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 18 ;;
   ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
     G "ret_dec_store" ::= 0 ;;
     RET) ;;
   CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
  ("$a" ::= V "u" + 20 ;;
   ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (BV.band 32 (V "op") 7 ==? 2) (
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
    ("$a" ::= V "u" + 19 ;;
     ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
      G "ret_dec_store" ::= 0 ;;
      RET) ;;
    CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
  G "ret_dec_store" ::= 1 ;;
  RET

def dec_aluBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 >? 160) (
      G "ret_dec_alu" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 128) (
      G "ret_dec_alu" ::= 1 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 32 (V "op") 8 ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
      CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2]) ;;
    G "ret_dec_alu" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 240 >? 208) (
    G "ret_dec_alu" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 240 ==? 208) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 7 ==? 7) (
      G "ret_dec_alu" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "k" !=? 16 &&? V "k" !=? 32 &&? V "k" !=? 64) (
      G "ret_dec_alu" ::= 0 ;;
      RET)) ;;
  ("$a" ::= V "u" + 18 ;;
   ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <? 13)) (
     G "ret_dec_alu" ::= 0 ;;
     RET) ;;
   CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 240 ==? 128) (
    G "ret_dec_alu" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 240 ==? 208) (
    CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
    "c" ::= G "ret_rec_code" ;;
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "rec_set_code" [V "r" + 0, V "r$b", V "r$e", BV.bor 32 (V "c") (BV.shl 32 (BV.cast 32 (V "k")) 4)] ;;
    G "ret_dec_alu" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (BV.band 32 (V "op") 8 ==? 0) (
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
    ("$a" ::= V "u" + 19 ;;
     ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
      G "ret_dec_alu" ::= 0 ;;
      RET) ;;
    CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
  G "ret_dec_alu" ::= 1 ;;
  RET

def dec_jumpBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  IF (V "e" ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 >? 64) (
      G "ret_dec_jump" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
      G "ret_dec_jump" ::= 1 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 32 (V "op") 8 ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
      CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2]) ;;
    ("$a" ::= V "u" + 16 ;;
     ASSERT (V "u$b" <=? V "u" + 16 &&? V "u" + 16 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "x"] ;;
    ("$a" ::= V "u" + 17 ;;
     ASSERT (V "u$b" <=? V "u" + 17 &&? V "u" + 17 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "x"]) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 >? 208) (
      G "ret_dec_jump" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 144) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (V "op" ==? BV.bor 32 5 144) (
        G "ret_dec_jump" ::= 1 ;;
        RET) (
        G "ret_dec_jump" ::= 0 ;;
        RET)) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 128) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "op" ==? BV.bor 32 5 128) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_jump" ::= 1 ;;
        RET) ;;
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "op" ==? BV.bor 32 (BV.bor 32 5 128) 8) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "t" ::= BV.add 64 (V "k") 3 ;;
        WHEN (!? (V "t" >=? 3 &&? V "t" <=? 13)) (
          G "ret_dec_jump" ::= 0 ;;
          RET) ;;
        CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "t"] ;;
        G "ret_dec_jump" ::= 1 ;;
        RET) ;;
      G "ret_dec_jump" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 0) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (BV.band 32 (V "op") 8 !=? 0) (
        G "ret_dec_jump" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "u" + 20 ;;
       ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
      G "ret_dec_jump" ::= 1 ;;
      RET) ;;
    ("$a" ::= V "u" + 18 ;;
     ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
       G "ret_dec_jump" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 32 (V "op") 8 ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
      ("$a" ::= V "u" + 19 ;;
       ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
        G "ret_dec_jump" ::= 0 ;;
        RET) ;;
      CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 20 ;;
     ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) ;;
  G "ret_dec_jump" ::= 1 ;;
  RET

def dec_retBody : Cmd :=
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "v" ::= BV.band 32 (V "op") 24 ;;
  IF (V "v" ==? 0) (
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
    G "ret_dec_ret" ::= 1 ;;
    RET) (
    IF (V "v" ==? 8) (
      CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2] ;;
      G "ret_dec_ret" ::= 1 ;;
      RET) (
      WHEN (V "v" ==? 16) (
        CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 1] ;;
        G "ret_dec_ret" ::= 1 ;;
        RET))) ;;
  G "ret_dec_ret" ::= 0 ;;
  RET

def dec_miscBody : Cmd :=
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "v" ::= BV.xor 32 (V "op") 7 ;;
  IF (V "v" ==? 0 ||? V "v" ==? 128) (
    G "ret_dec_misc" ::= 1 ;;
    RET) (
    G "ret_dec_misc" ::= 0 ;;
    RET)

def dec_oneBody : Cmd :=
  ("$a" ::= V "r" + 784 ;;
   ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
   "o" ::= A "mem" (V "$a") ;;
   "o$b" ::= A "mbase" (V "$a") ;;
   "o$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "x" !=? 0) (CALL "memset" [V "x" + 0, V "x$b", V "x$e", 0, 96 + 104]) ;;
  CALL "rec_empty" [V "r" + 0, V "r$b", V "r$e"] ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  CALL "rec_set_code" [V "r" + 0, V "r$b", V "r$e", V "op"] ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "c" ::= BV.band 32 (V "op") 7 ;;
  IF (V "c" ==? 0) (
    CALL "dec_load" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
    G "ret_dec_one" ::= G "ret_dec_load" ;;
    RET) (
    IF (V "c" ==? 1) (
      CALL "dec_load" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
      G "ret_dec_one" ::= G "ret_dec_load" ;;
      RET) (
      IF (V "c" ==? 2) (
        CALL "dec_store" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
        G "ret_dec_one" ::= G "ret_dec_store" ;;
        RET) (
        IF (V "c" ==? 3) (
          CALL "dec_store" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
          G "ret_dec_one" ::= G "ret_dec_store" ;;
          RET) (
          IF (V "c" ==? 4) (
            CALL "dec_alu" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
            G "ret_dec_one" ::= G "ret_dec_alu" ;;
            RET) (
            IF (V "c" ==? 5) (
              CALL "dec_jump" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
              G "ret_dec_one" ::= G "ret_dec_jump" ;;
              RET) (
              IF (V "c" ==? 6) (
                (("$a" ::= V "h" + 4 ;;
                  ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
                  "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                 "e" ::= BV.band 32 (V "e") 1) ;;
                WHEN (V "e" !=? 0) (
                  G "ret_dec_one" ::= 0 ;;
                  RET) ;;
                CALL "dec_ret" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
                G "ret_dec_one" ::= G "ret_dec_ret" ;;
                RET) (
                IF (V "c" ==? 7) (
                  (("$a" ::= V "h" + 4 ;;
                    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
                    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   "e" ::= BV.band 32 (V "e") 1) ;;
                  IF (V "e" !=? 0) (
                    CALL "dec_alu" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
                    G "ret_dec_one" ::= G "ret_dec_alu" ;;
                    RET) (
                    CALL "dec_misc" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
                    G "ret_dec_one" ::= G "ret_dec_misc" ;;
                    RET)) (
                  G "ret_dec_one" ::= 0 ;;
                  RET))))))))

def pf_decodeBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  IF (V "e" !=? 0) (
    CALL "take_wide" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e", V "n"] ;;
    "u" ::= G "ret_take_wide" + 0 ;;
    "u$b" ::= G "ret_take_wide$b" ;;
    "u$e" ::= G "ret_take_wide$e") (
    CALL "take_classic" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e", V "n"] ;;
    "u" ::= G "ret_take_classic" + 0 ;;
    "u$b" ::= G "ret_take_classic$b" ;;
    "u$e" ::= G "ret_take_classic$e") ;;
  WHEN (V "u" ==? 0) (
    G "ret_pf_decode" ::= 0 ;;
    RET) ;;
  CALL "dec_one" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
  WHEN (G "ret_dec_one" ==? 0) (
    CALL "free" [V "u" + 0, V "u$b", V "u$e"] ;;
    G "ret_pf_decode" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 22 ;;
   ASSERT (V "u$b" <=? V "u" + 22 &&? V "u" + 22 + 1 <=? V "u$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "s" ;;
   "$a" ::= V "size" + 0 ;;
   ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 2 <=? V "size$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  CALL "free" [V "u" + 0, V "u$b", V "u$e"] ;;
  G "ret_pf_decode" ::= 1 ;;
  RET

def id_loadBody : Cmd :=
  "s" ::= BV.band 32 (V "op") 24 ;;
  IF (V "s" ==? 0) (
    IF (BV.band 32 (V "op") 7 ==? 0) (
      G "ret_id_load" ::= 33 ;;
      RET) (
      G "ret_id_load" ::= 37 ;;
      RET)) (
    IF (V "s" ==? 8) (
      IF (BV.band 32 (V "op") 7 ==? 0) (
        G "ret_id_load" ::= 34 ;;
        RET) (
        G "ret_id_load" ::= 38 ;;
        RET)) (
      IF (V "s" ==? 16) (
        IF (BV.band 32 (V "op") 7 ==? 0) (
          G "ret_id_load" ::= 35 ;;
          RET) (
          G "ret_id_load" ::= 39 ;;
          RET)) (
        WHEN (V "s" ==? 24) (
          IF (BV.band 32 (V "op") 7 ==? 0) (
            G "ret_id_load" ::= 36 ;;
            RET) (
            G "ret_id_load" ::= 40 ;;
            RET))))) ;;
  G "ret_id_load" ::= 0 ;;
  RET

def id_storeBody : Cmd :=
  WHEN (V "op" ==? 195) (
    G "ret_id_store" ::= 49 ;;
    RET) ;;
  WHEN (V "op" ==? 219) (
    G "ret_id_store" ::= 50 ;;
    RET) ;;
  "s" ::= BV.band 32 (V "op") 24 ;;
  IF (V "s" ==? 0) (
    IF (BV.band 32 (V "op") 7 ==? 2) (
      G "ret_id_store" ::= 41 ;;
      RET) (
      G "ret_id_store" ::= 45 ;;
      RET)) (
    IF (V "s" ==? 8) (
      IF (BV.band 32 (V "op") 7 ==? 2) (
        G "ret_id_store" ::= 42 ;;
        RET) (
        G "ret_id_store" ::= 46 ;;
        RET)) (
      IF (V "s" ==? 16) (
        IF (BV.band 32 (V "op") 7 ==? 2) (
          G "ret_id_store" ::= 43 ;;
          RET) (
          G "ret_id_store" ::= 47 ;;
          RET)) (
        WHEN (V "s" ==? 24) (
          IF (BV.band 32 (V "op") 7 ==? 2) (
            G "ret_id_store" ::= 44 ;;
            RET) (
            G "ret_id_store" ::= 48 ;;
            RET))))) ;;
  G "ret_id_store" ::= 0 ;;
  RET

def id_aluBody : Cmd :=
  WHEN (BV.band 32 (V "op") 240 ==? 208) (
    "t" ::= BV.xor 32 (BV.xor 32 (V "op") 4) 208 ;;
    IF (V "t" ==? 256) (
      G "ret_id_alu" ::= 27 ;;
      RET) (
      IF (V "t" ==? 512) (
        G "ret_id_alu" ::= 28 ;;
        RET) (
        IF (V "t" ==? 1024) (
          G "ret_id_alu" ::= 29 ;;
          RET) (
          IF (V "t" ==? 264) (
            G "ret_id_alu" ::= 30 ;;
            RET) (
            IF (V "t" ==? 520) (
              G "ret_id_alu" ::= 31 ;;
              RET) (
              WHEN (V "t" ==? 1032) (
                G "ret_id_alu" ::= 32 ;;
                RET)))))) ;;
    G "ret_id_alu" ::= 0 ;;
    RET) ;;
  "s" ::= BV.band 32 (V "op") 240 ;;
  IF (V "s" ==? 0) (
    IF (BV.band 32 (V "op") 7 ==? 4) (
      G "ret_id_alu" ::= 1 ;;
      RET) (
      G "ret_id_alu" ::= 14 ;;
      RET)) (
    IF (V "s" ==? 16) (
      IF (BV.band 32 (V "op") 7 ==? 4) (
        G "ret_id_alu" ::= 2 ;;
        RET) (
        G "ret_id_alu" ::= 15 ;;
        RET)) (
      IF (V "s" ==? 32) (
        IF (BV.band 32 (V "op") 7 ==? 4) (
          G "ret_id_alu" ::= 3 ;;
          RET) (
          G "ret_id_alu" ::= 16 ;;
          RET)) (
        IF (V "s" ==? 48) (
          IF (BV.band 32 (V "op") 7 ==? 4) (
            G "ret_id_alu" ::= 4 ;;
            RET) (
            G "ret_id_alu" ::= 17 ;;
            RET)) (
          IF (V "s" ==? 64) (
            IF (BV.band 32 (V "op") 7 ==? 4) (
              G "ret_id_alu" ::= 5 ;;
              RET) (
              G "ret_id_alu" ::= 18 ;;
              RET)) (
            IF (V "s" ==? 80) (
              IF (BV.band 32 (V "op") 7 ==? 4) (
                G "ret_id_alu" ::= 6 ;;
                RET) (
                G "ret_id_alu" ::= 19 ;;
                RET)) (
              IF (V "s" ==? 96) (
                IF (BV.band 32 (V "op") 7 ==? 4) (
                  G "ret_id_alu" ::= 7 ;;
                  RET) (
                  G "ret_id_alu" ::= 20 ;;
                  RET)) (
                IF (V "s" ==? 112) (
                  IF (BV.band 32 (V "op") 7 ==? 4) (
                    G "ret_id_alu" ::= 8 ;;
                    RET) (
                    G "ret_id_alu" ::= 21 ;;
                    RET)) (
                  IF (V "s" ==? 128) (
                    IF (BV.band 32 (V "op") 7 ==? 4) (
                      G "ret_id_alu" ::= 9 ;;
                      RET) (
                      G "ret_id_alu" ::= 22 ;;
                      RET)) (
                    IF (V "s" ==? 144) (
                      IF (BV.band 32 (V "op") 7 ==? 4) (
                        G "ret_id_alu" ::= 10 ;;
                        RET) (
                        G "ret_id_alu" ::= 23 ;;
                        RET)) (
                      IF (V "s" ==? 160) (
                        IF (BV.band 32 (V "op") 7 ==? 4) (
                          G "ret_id_alu" ::= 11 ;;
                          RET) (
                          G "ret_id_alu" ::= 24 ;;
                          RET)) (
                        IF (V "s" ==? 176) (
                          IF (BV.band 32 (V "op") 7 ==? 4) (
                            G "ret_id_alu" ::= 12 ;;
                            RET) (
                            G "ret_id_alu" ::= 25 ;;
                            RET)) (
                          WHEN (V "s" ==? 192) (
                            IF (BV.band 32 (V "op") 7 ==? 4) (
                              G "ret_id_alu" ::= 13 ;;
                              RET) (
                              G "ret_id_alu" ::= 26 ;;
                              RET)))))))))))))) ;;
  G "ret_id_alu" ::= 0 ;;
  RET

def id_jumpBody : Cmd :=
  WHEN (V "op" ==? 141) (
    G "ret_id_jump" ::= 60 ;;
    RET) ;;
  "s" ::= BV.band 32 (V "op") 240 ;;
  IF (V "s" ==? 0) (
    G "ret_id_jump" ::= 51 ;;
    RET) (
    IF (V "s" ==? 16) (
      G "ret_id_jump" ::= 52 ;;
      RET) (
      IF (V "s" ==? 32) (
        G "ret_id_jump" ::= 53 ;;
        RET) (
        IF (V "s" ==? 48) (
          G "ret_id_jump" ::= 54 ;;
          RET) (
          IF (V "s" ==? 64) (
            G "ret_id_jump" ::= 55 ;;
            RET) (
            IF (V "s" ==? 80) (
              G "ret_id_jump" ::= 56 ;;
              RET) (
              IF (V "s" ==? 96) (
                G "ret_id_jump" ::= 57 ;;
                RET) (
                IF (V "s" ==? 112) (
                  G "ret_id_jump" ::= 58 ;;
                  RET) (
                  IF (V "s" ==? 128) (
                    G "ret_id_jump" ::= 59 ;;
                    RET) (
                    IF (V "s" ==? 144) (
                      G "ret_id_jump" ::= 61 ;;
                      RET) (
                      IF (V "s" ==? 160) (
                        G "ret_id_jump" ::= 62 ;;
                        RET) (
                        IF (V "s" ==? 176) (
                          G "ret_id_jump" ::= 63 ;;
                          RET) (
                          IF (V "s" ==? 192) (
                            G "ret_id_jump" ::= 64 ;;
                            RET) (
                            WHEN (V "s" ==? 208) (
                              G "ret_id_jump" ::= 65 ;;
                              RET)))))))))))))) ;;
  G "ret_id_jump" ::= 0 ;;
  RET

def rg_noteBody : Cmd :=
  WHEN (V "id" ==? 0) RET ;;
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" !=? 0) (
    IF (V "id" ==? 33 ||? (V "id" ==? 34 ||? (V "id" ==? 35 ||? (V "id" ==? 36 ||? BExpr.ff)))) (
      WHEN (BV.band 32 (V "op") 224 ==? 32 ||? BV.band 32 (V "op") 224 ==? 64) (
        ("$a" ::= V "x" + 82 ;;
         ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "x" + 42 ;;
         "$v" ::= 40 ;;
         ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$v" ::= 3 ;;
         "$a" ::= V "q" + 2 * V "c" ;;
         ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("$a" ::= V "x" + 82 ;;
         ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.add 8 (V "c") 1 ;;
        "$a" ::= V "x" + 82 ;;
        ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) (
      WHEN (V "id" ==? 61) (
        ("$a" ::= V "x" + 40 ;;
         ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "x" + 0 ;;
         "$v" ::= 40 ;;
         ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$v" ::= 3 ;;
         "$a" ::= V "q" + 2 * V "c" ;;
         ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("$a" ::= V "x" + 40 ;;
         ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.add 8 (V "c") 1 ;;
        "$a" ::= V "x" + 40 ;;
        ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) ;;
    RET) ;;
  "m" ::= BV.band 32 (V "op") 7 ;;
  IF (V "m" ==? 0) (
    ("$a" ::= V "x" + 82 ;;
     ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "x" + 42 ;;
     "$v" ::= 40 ;;
     ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$v" ::= 1 ;;
     "$a" ::= V "q" + 2 * V "c" ;;
     ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$a" ::= V "x" + 82 ;;
     ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "$v" ::= BV.add 8 (V "c") 1 ;;
    "$a" ::= V "x" + 82 ;;
    ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) (
    IF (V "m" ==? 1) (
      ("$a" ::= V "x" + 82 ;;
       ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= V "x" + 42 ;;
       "$v" ::= 40 ;;
       ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$v" ::= 2 ;;
       "$a" ::= V "q" + 2 * V "c" ;;
       ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("$a" ::= V "x" + 82 ;;
       ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      "$v" ::= BV.add 8 (V "c") 1 ;;
      "$a" ::= V "x" + 82 ;;
      ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      IF (V "m" ==? 2) (
        ("$a" ::= V "x" + 40 ;;
         ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "x" + 0 ;;
         "$v" ::= 40 ;;
         ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$v" ::= 1 ;;
         "$a" ::= V "q" + 2 * V "c" ;;
         ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("$a" ::= V "x" + 40 ;;
         ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.add 8 (V "c") 1 ;;
        "$a" ::= V "x" + 40 ;;
        ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        IF (V "m" ==? 3) (
          ("$a" ::= V "x" + 40 ;;
           ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "x" + 0 ;;
           "$v" ::= 40 ;;
           ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
           "q" ::= V "$a" ;;
           "q$b" ::= V "$a" ;;
           "q$e" ::= V "$a" + V "$v") ;;
          ("$v" ::= 2 ;;
           "$a" ::= V "q" + 2 * V "c" ;;
           ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           SKIP) ;;
          ("$a" ::= V "x" + 40 ;;
           ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          "$v" ::= BV.add 8 (V "c") 1 ;;
          "$a" ::= V "x" + 40 ;;
          ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) (
          IF (V "m" ==? 4) (
            (("$a" ::= V "x" + 40 ;;
              ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("$a" ::= V "x" + 0 ;;
              "$v" ::= 40 ;;
              ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             ("$v" ::= 1 ;;
              "$a" ::= V "q" + 2 * V "c" ;;
              ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              SKIP) ;;
             ("$a" ::= V "x" + 40 ;;
              ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             "$v" ::= BV.add 8 (V "c") 1 ;;
             "$a" ::= V "x" + 40 ;;
             ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$a" ::= V "x" + 82 ;;
             ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$a" ::= V "x" + 42 ;;
             "$v" ::= 40 ;;
             ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
             "q" ::= V "$a" ;;
             "q$b" ::= V "$a" ;;
             "q$e" ::= V "$a" + V "$v") ;;
            ("$v" ::= 1 ;;
             "$a" ::= V "q" + 2 * V "c" ;;
             ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             SKIP) ;;
            ("$a" ::= V "x" + 82 ;;
             ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            "$v" ::= BV.add 8 (V "c") 1 ;;
            "$a" ::= V "x" + 82 ;;
            ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) (
            IF (V "m" ==? 5) (
              WHEN (V "id" !=? 51) (
                ("$a" ::= V "x" + 40 ;;
                 ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                ("$a" ::= V "x" + 0 ;;
                 "$v" ::= 40 ;;
                 ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                 "q" ::= V "$a" ;;
                 "q$b" ::= V "$a" ;;
                 "q$e" ::= V "$a" + V "$v") ;;
                ("$v" ::= 1 ;;
                 "$a" ::= V "q" + 2 * V "c" ;;
                 ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 SKIP) ;;
                ("$a" ::= V "x" + 40 ;;
                 ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                "$v" ::= BV.add 8 (V "c") 1 ;;
                "$a" ::= V "x" + 40 ;;
                ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP)) (
              WHEN (V "m" ==? 7) (
                IF (V "id" ==? 67) (
                  (("$a" ::= V "x" + 40 ;;
                    ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   ("$a" ::= V "x" + 0 ;;
                    "$v" ::= 40 ;;
                    ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                    "q" ::= V "$a" ;;
                    "q$b" ::= V "$a" ;;
                    "q$e" ::= V "$a" + V "$v") ;;
                   ("$v" ::= 1 ;;
                    "$a" ::= V "q" + 2 * V "c" ;;
                    ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    SKIP) ;;
                   ("$a" ::= V "x" + 40 ;;
                    ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   "$v" ::= BV.add 8 (V "c") 1 ;;
                   "$a" ::= V "x" + 40 ;;
                   ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 82 ;;
                   ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  ("$a" ::= V "x" + 42 ;;
                   "$v" ::= 40 ;;
                   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                   "q" ::= V "$a" ;;
                   "q$b" ::= V "$a" ;;
                   "q$e" ::= V "$a" + V "$v") ;;
                  ("$v" ::= 2 ;;
                   "$a" ::= V "q" + 2 * V "c" ;;
                   ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 82 ;;
                   ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  "$v" ::= BV.add 8 (V "c") 1 ;;
                  "$a" ::= V "x" + 82 ;;
                  ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  SKIP) (
                  (("$a" ::= V "x" + 40 ;;
                    ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   ("$a" ::= V "x" + 0 ;;
                    "$v" ::= 40 ;;
                    ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                    "q" ::= V "$a" ;;
                    "q$b" ::= V "$a" ;;
                    "q$e" ::= V "$a" + V "$v") ;;
                   ("$v" ::= 2 ;;
                    "$a" ::= V "q" + 2 * V "c" ;;
                    ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    SKIP) ;;
                   ("$a" ::= V "x" + 40 ;;
                    ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   "$v" ::= BV.add 8 (V "c") 1 ;;
                   "$a" ::= V "x" + 40 ;;
                   ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 82 ;;
                   ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  ("$a" ::= V "x" + 42 ;;
                   "$v" ::= 40 ;;
                   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                   "q" ::= V "$a" ;;
                   "q$b" ::= V "$a" ;;
                   "q$e" ::= V "$a" + V "$v") ;;
                  ("$v" ::= 1 ;;
                   "$a" ::= V "q" + 2 * V "c" ;;
                   ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 82 ;;
                   ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  "$v" ::= BV.add 8 (V "c") 1 ;;
                  "$a" ::= V "x" + 82 ;;
                  ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  SKIP))))))))

def pf_idBody : Cmd :=
  ("$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  "id" ::= 0 ;;
  "m" ::= BV.band 32 (V "op") 7 ;;
  IF (V "m" ==? 0) (
    CALL "id_load" [V "op"] ;;
    "id" ::= G "ret_id_load" ;;
    WHEN (V "x" !=? 0) (
      ("$a" ::= V "x" + 91 ;;
       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= V "x" + 83 ;;
       "$v" ::= 8 ;;
       ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$v" ::= 1 ;;
       "$a" ::= V "q" + V "c" ;;
       ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= V "x" + 91 ;;
       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      "$v" ::= BV.add 8 (V "c") 1 ;;
      "$a" ::= V "x" + 91 ;;
      ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP)) (
    IF (V "m" ==? 1) (
      CALL "id_load" [V "op"] ;;
      "id" ::= G "ret_id_load" ;;
      WHEN (V "x" !=? 0) (
        ("$a" ::= V "x" + 91 ;;
         ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "x" + 83 ;;
         "$v" ::= 8 ;;
         ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$v" ::= 1 ;;
         "$a" ::= V "q" + V "c" ;;
         ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$a" ::= V "x" + 91 ;;
         ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.add 8 (V "c") 1 ;;
        "$a" ::= V "x" + 91 ;;
        ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) (
      IF (V "m" ==? 2) (
        CALL "id_store" [V "op"] ;;
        "id" ::= G "ret_id_store" ;;
        WHEN (V "x" !=? 0) (
          ("$a" ::= V "x" + 91 ;;
           ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "x" + 83 ;;
           "$v" ::= 8 ;;
           ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
           "q" ::= V "$a" ;;
           "q$b" ::= V "$a" ;;
           "q$e" ::= V "$a" + V "$v") ;;
          ("$v" ::= 2 ;;
           "$a" ::= V "q" + V "c" ;;
           ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$a" ::= V "x" + 91 ;;
           ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          "$v" ::= BV.add 8 (V "c") 1 ;;
          "$a" ::= V "x" + 91 ;;
          ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP)) (
        IF (V "m" ==? 3) (
          CALL "id_store" [V "op"] ;;
          "id" ::= G "ret_id_store" ;;
          WHEN (V "x" !=? 0) (
            ("$a" ::= V "x" + 91 ;;
             ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$a" ::= V "x" + 83 ;;
             "$v" ::= 8 ;;
             ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
             "q" ::= V "$a" ;;
             "q$b" ::= V "$a" ;;
             "q$e" ::= V "$a" + V "$v") ;;
            ("$v" ::= 2 ;;
             "$a" ::= V "q" + V "c" ;;
             ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$a" ::= V "x" + 91 ;;
             ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            "$v" ::= BV.add 8 (V "c") 1 ;;
            "$a" ::= V "x" + 91 ;;
            ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP)) (
          IF (V "m" ==? 4) (
            CALL "id_alu" [V "op"] ;;
            "id" ::= G "ret_id_alu" ;;
            WHEN (V "x" !=? 0) (
              ("$a" ::= V "x" + 91 ;;
               ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              ("$a" ::= V "x" + 83 ;;
               "$v" ::= 8 ;;
               ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
               "q" ::= V "$a" ;;
               "q$b" ::= V "$a" ;;
               "q$e" ::= V "$a" + V "$v") ;;
              ("$v" ::= 3 ;;
               "$a" ::= V "q" + V "c" ;;
               ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              ("$a" ::= V "x" + 91 ;;
               ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              "$v" ::= BV.add 8 (V "c") 1 ;;
              "$a" ::= V "x" + 91 ;;
              ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP)) (
            IF (V "m" ==? 5) (
              "g" ::= 4 ;;
              CALL "id_jump" [V "op"] ;;
              "id" ::= G "ret_id_jump" ;;
              IF (V "id" ==? 59 ||? V "id" ==? 60) (
                "g" ::= 5) (
                WHEN (V "id" ==? 61) ("g" ::= 6)) ;;
              WHEN (V "x" !=? 0) (
                ("$a" ::= V "x" + 91 ;;
                 ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                ("$a" ::= V "x" + 83 ;;
                 "$v" ::= 8 ;;
                 ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                 "q" ::= V "$a" ;;
                 "q$b" ::= V "$a" ;;
                 "q$e" ::= V "$a" + V "$v") ;;
                ("$v" ::= V "g" ;;
                 "$a" ::= V "q" + V "c" ;;
                 ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) ;;
                ("$a" ::= V "x" + 91 ;;
                 ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                "$v" ::= BV.add 8 (V "c") 1 ;;
                "$a" ::= V "x" + 91 ;;
                ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP)) (
              IF (V "m" ==? 6) (
                "id" ::= 66 ;;
                WHEN (V "x" !=? 0) (
                  ("$a" ::= V "x" + 91 ;;
                   ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  ("$a" ::= V "x" + 83 ;;
                   "$v" ::= 8 ;;
                   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                   "q" ::= V "$a" ;;
                   "q$b" ::= V "$a" ;;
                   "q$e" ::= V "$a" + V "$v") ;;
                  ("$v" ::= 6 ;;
                   "$a" ::= V "q" + V "c" ;;
                   ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 91 ;;
                   ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  "$v" ::= BV.add 8 (V "c") 1 ;;
                  "$a" ::= V "x" + 91 ;;
                  ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  SKIP)) (
                WHEN (V "m" ==? 7) (
                  (("$a" ::= V "h" + 4 ;;
                    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
                    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   "e" ::= BV.band 32 (V "e") 1) ;;
                  IF (V "e" !=? 0) (
                    CALL "id_alu" [V "op"] ;;
                    "id" ::= G "ret_id_alu" ;;
                    WHEN (V "x" !=? 0) (
                      ("$a" ::= V "x" + 91 ;;
                       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                      ("$a" ::= V "x" + 83 ;;
                       "$v" ::= 8 ;;
                       ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                       "q" ::= V "$a" ;;
                       "q$b" ::= V "$a" ;;
                       "q$e" ::= V "$a" + V "$v") ;;
                      ("$v" ::= 3 ;;
                       "$a" ::= V "q" + V "c" ;;
                       ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       SKIP) ;;
                      ("$a" ::= V "x" + 91 ;;
                       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                      "$v" ::= BV.add 8 (V "c") 1 ;;
                      "$a" ::= V "x" + 91 ;;
                      ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                      SKIP)) (
                    IF (BV.band 32 (V "op") 128 ==? 128) ("id" ::= 68) ("id" ::= 67) ;;
                    WHEN (V "x" !=? 0) (
                      ("$a" ::= V "x" + 91 ;;
                       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                      ("$a" ::= V "x" + 83 ;;
                       "$v" ::= 8 ;;
                       ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                       "q" ::= V "$a" ;;
                       "q$b" ::= V "$a" ;;
                       "q$e" ::= V "$a" + V "$v") ;;
                      ("$v" ::= 7 ;;
                       "$a" ::= V "q" + V "c" ;;
                       ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       SKIP) ;;
                      ("$a" ::= V "x" + 91 ;;
                       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                      "$v" ::= BV.add 8 (V "c") 1 ;;
                      "$a" ::= V "x" + 91 ;;
                      ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                      SKIP)))))))))) ;;
  ("$v" ::= V "id" ;;
   "$a" ::= V "o" + 0 ;;
   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  WHEN (V "x" !=? 0) (
    CALL "rg_note" [V "h" + 0, V "h$b", V "h$e", V "x" + 0, V "x$b", V "x$e", V "id", V "op"])

def pf_nameBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" ==? 0) (
    IF (V "id" ==? 33) (
      (G "ret_pf_name" ::= G "g_ld" + 0 ;;
       G "ret_pf_name$b" ::= G "g_ld$b" ;;
       G "ret_pf_name$e" ::= G "g_ld$e") ;;
      RET) (
      IF (V "id" ==? 37) (
        (G "ret_pf_name" ::= G "g_ldx" + 0 ;;
         G "ret_pf_name$b" ::= G "g_ldx$b" ;;
         G "ret_pf_name$e" ::= G "g_ldx$e") ;;
        RET) (
        IF (V "id" ==? 41) (
          (G "ret_pf_name" ::= G "g_st" + 0 ;;
           G "ret_pf_name$b" ::= G "g_st$b" ;;
           G "ret_pf_name$e" ::= G "g_st$e") ;;
          RET) (
          WHEN (V "id" ==? 45) (
            (G "ret_pf_name" ::= G "g_stx" + 0 ;;
             G "ret_pf_name$b" ::= G "g_stx$b" ;;
             G "ret_pf_name$e" ::= G "g_stx$e") ;;
            RET))))) ;;
  CALL "name_of" [G "g_names" + 0, G "g_names$b", G "g_names$e", 69, V "id"] ;;
  (G "ret_pf_name" ::= G "ret_name_of" + 0 ;;
   G "ret_pf_name$b" ::= G "ret_name_of$b" ;;
   G "ret_pf_name$e" ::= G "ret_name_of$e") ;;
  RET

def pf_regBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" !=? 0) (
    WHEN (V "v" <? 3 ||? V "v" >? 13) (
      (G "ret_pf_reg" ::= 0 ;;
       G "ret_pf_reg$b" ::= 0 ;;
       G "ret_pf_reg$e" ::= 0) ;;
      RET) ;;
    ("$a" ::= G "g_rn" + 4 * (V "v" - 3) ;;
     "$v" ::= 4 ;;
     ASSERT (V "$v" >=? 0 &&? G "g_rn$b" <=? V "$a" &&? V "$a" + V "$v" <=? G "g_rn$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    (G "ret_pf_reg" ::= V "q" + 0 ;;
     G "ret_pf_reg$b" ::= V "q$b" ;;
     G "ret_pf_reg$e" ::= V "q$e") ;;
    RET) ;;
  IF (V "v" ==? 1) (
    (G "ret_pf_reg" ::= G "g_ra" + 0 ;;
     G "ret_pf_reg$b" ::= G "g_ra$b" ;;
     G "ret_pf_reg$e" ::= G "g_ra$e") ;;
    RET) (
    IF (V "v" ==? 2) (
      (G "ret_pf_reg" ::= G "g_rx" + 0 ;;
       G "ret_pf_reg$b" ::= G "g_rx$b" ;;
       G "ret_pf_reg$e" ::= G "g_rx$e") ;;
      RET) (
      G "ret_pf_reg" ::= 0 ;;
      G "ret_pf_reg$b" ::= 0 ;;
      G "ret_pf_reg$e" ::= 0))

def op_nextBody : Cmd :=
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.add 8 (V "c") 1 ;;
   "$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "f" + 8 ;;
   "$v" ::= 96 ;;
   ASSERT (V "$v" >=? 0 &&? V "f$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "f$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("q" ::= V "q" + 24 * V "c" ;;
   "q$b" ::= V "q$b" ;;
   "q$e" ::= V "q$e") ;;
  (G "ret_op_next" ::= V "q" + 0 ;;
   G "ret_op_next$b" ::= V "q$b" ;;
   G "ret_op_next$e" ::= V "q$e") ;;
  RET

def op_regBody : Cmd :=
  CALL "op_next" [V "f" + 0, V "f$b", V "f$e"] ;;
  ("q" ::= G "ret_op_next" + 0 ;;
   "q$b" ::= G "ret_op_next$b" ;;
   "q$e" ::= G "ret_op_next$e") ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "v" ;;
   "$a" ::= V "q" + 8 ;;
   ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 1 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "$v" ::= V "ac" ;;
  "$a" ::= V "q" + 16 ;;
  ASSERT (V "q$b" <=? V "q" + 16 &&? V "q" + 16 + 1 <=? V "q$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def op_immBody : Cmd :=
  CALL "op_next" [V "f" + 0, V "f$b", V "f$e"] ;;
  ("q" ::= G "ret_op_next" + 0 ;;
   "q$b" ::= G "ret_op_next$b" ;;
   "q$e" ::= G "ret_op_next$e") ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "q" + 8 ;;
  ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 8 <=? V "q$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def op_offBody : Cmd :=
  CALL "op_next" [V "f" + 0, V "f$b", V "f$e"] ;;
  ("q" ::= G "ret_op_next" + 0 ;;
   "q$b" ::= G "ret_op_next$b" ;;
   "q$e" ::= G "ret_op_next$e") ;;
  ("$v" ::= 3 ;;
   "$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "q" + 8 ;;
  ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def op_memBody : Cmd :=
  CALL "op_next" [V "f" + 0, V "f$b", V "f$e"] ;;
  ("q" ::= G "ret_op_next" + 0 ;;
   "q$b" ::= G "ret_op_next$b" ;;
   "q$e" ::= G "ret_op_next$e") ;;
  ("$v" ::= 4 ;;
   "$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "b" ;;
   "$a" ::= V "q" + 8 ;;
   ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "q" + 12 ;;
  ASSERT (V "q$b" <=? V "q" + 12 &&? V "q" + 12 + 4 <=? V "q$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def op_slotBody : Cmd :=
  CALL "op_next" [V "f" + 0, V "f$b", V "f$e"] ;;
  ("q" ::= G "ret_op_next" + 0 ;;
   "q$b" ::= G "ret_op_next$b" ;;
   "q$e" ::= G "ret_op_next$e") ;;
  ("$v" ::= 5 ;;
   "$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "q" + 8 ;;
  ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def op_mshBody : Cmd :=
  CALL "op_next" [V "f" + 0, V "f$b", V "f$e"] ;;
  ("q" ::= G "ret_op_next" + 0 ;;
   "q$b" ::= G "ret_op_next$b" ;;
   "q$e" ::= G "ret_op_next$e") ;;
  ("$v" ::= 6 ;;
   "$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "q" + 8 ;;
  ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def op_extBody : Cmd :=
  CALL "op_next" [V "f" + 0, V "f$b", V "f$e"] ;;
  ("q" ::= G "ret_op_next" + 0 ;;
   "q$b" ::= G "ret_op_next$b" ;;
   "q$e" ::= G "ret_op_next$e") ;;
  ("$v" ::= 7 ;;
   "$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "q" + 8 ;;
  ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def ops_ofBody : Cmd :=
  CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
  "op" ::= G "ret_rec_code" ;;
  CALL "rec_nargs" [V "r" + 0, V "r$b", V "r$e"] ;;
  "n" ::= G "ret_rec_nargs" ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  WHEN (BV.band 32 (V "op") 7 ==? 0 ||? BV.band 32 (V "op") 7 ==? 1) (
    "md" ::= BV.band 32 (V "op") 224 ;;
    IF (V "md" ==? 0) (
      (("$a" ::= V "r" + 800 ;;
        ASSERT (V "r$b" <=? V "r" + 800 &&? V "r" + 800 + 8 <=? V "r$e") ;;
        "h" ::= A "mem" (V "$a") ;;
        "h$b" ::= A "mbase" (V "$a") ;;
        "h$e" ::= A "mend" (V "$a")) ;;
       ("$a" ::= V "h" + 4 ;;
        ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
        "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "e" ::= BV.band 32 (V "e") 1) ;;
      IF (V "e" !=? 0) (
        (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
         ("a" ::= G "ret_rec_arg" + 0 ;;
          "a$b" ::= G "ret_rec_arg$b" ;;
          "a$e" ::= G "ret_rec_arg$e") ;;
         CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
         "u" ::= G "ret_arg_r") ;;
        CALL "op_reg" [V "f" + 0, V "f$b", V "f$e", V "u", 2] ;;
        (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 1] ;;
         ("a" ::= G "ret_rec_arg" + 0 ;;
          "a$b" ::= G "ret_rec_arg$b" ;;
          "a$e" ::= G "ret_rec_arg$e") ;;
         CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
         "v" ::= G "ret_arg_k") ;;
        CALL "op_imm" [V "f" + 0, V "f$b", V "f$e", V "v"]) (
        (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
         ("a" ::= G "ret_rec_arg" + 0 ;;
          "a$b" ::= G "ret_rec_arg$b" ;;
          "a$e" ::= G "ret_rec_arg$e") ;;
         CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
         "v" ::= G "ret_arg_k") ;;
        CALL "op_imm" [V "f" + 0, V "f$b", V "f$e", V "v"])) (
      IF (V "md" ==? 32) (
        (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
         ("a" ::= G "ret_rec_arg" + 0 ;;
          "a$b" ::= G "ret_rec_arg$b" ;;
          "a$e" ::= G "ret_rec_arg$e") ;;
         CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
         "v" ::= G "ret_arg_k") ;;
        CALL "op_mem" [V "f" + 0, V "f$b", V "f$e", 0, BV.cast 32 (V "v")]) (
        IF (V "md" ==? 64) (
          (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
           ("a" ::= G "ret_rec_arg" + 0 ;;
            "a$b" ::= G "ret_rec_arg$b" ;;
            "a$e" ::= G "ret_rec_arg$e") ;;
           CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
           "u" ::= G "ret_arg_r") ;;
          (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 1] ;;
           ("a" ::= G "ret_rec_arg" + 0 ;;
            "a$b" ::= G "ret_rec_arg$b" ;;
            "a$e" ::= G "ret_rec_arg$e") ;;
           CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
           "v" ::= G "ret_arg_k") ;;
          CALL "op_mem" [V "f" + 0, V "f$b", V "f$e", V "u", BV.cast 32 (V "v")]) (
          IF (V "md" ==? 96) (
            (("$a" ::= V "r" + 800 ;;
              ASSERT (V "r$b" <=? V "r" + 800 &&? V "r" + 800 + 8 <=? V "r$e") ;;
              "h" ::= A "mem" (V "$a") ;;
              "h$b" ::= A "mbase" (V "$a") ;;
              "h$e" ::= A "mend" (V "$a")) ;;
             ("$a" ::= V "h" + 4 ;;
              ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
              "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             "e" ::= BV.band 32 (V "e") 1) ;;
            IF (V "e" !=? 0) (
              (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
               ("a" ::= G "ret_rec_arg" + 0 ;;
                "a$b" ::= G "ret_rec_arg$b" ;;
                "a$e" ::= G "ret_rec_arg$e") ;;
               CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
               "u" ::= G "ret_arg_r") ;;
              CALL "op_reg" [V "f" + 0, V "f$b", V "f$e", V "u", 2] ;;
              (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 1] ;;
               ("a" ::= G "ret_rec_arg" + 0 ;;
                "a$b" ::= G "ret_rec_arg$b" ;;
                "a$e" ::= G "ret_rec_arg$e") ;;
               CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
               "u" ::= G "ret_arg_r") ;;
              (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 2] ;;
               ("a" ::= G "ret_rec_arg" + 0 ;;
                "a$b" ::= G "ret_rec_arg$b" ;;
                "a$e" ::= G "ret_rec_arg$e") ;;
               CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
               "v" ::= G "ret_arg_k") ;;
              CALL "op_mem" [V "f" + 0, V "f$b", V "f$e", V "u", BV.cast 32 (V "v")]) (
              (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
               ("a" ::= G "ret_rec_arg" + 0 ;;
                "a$b" ::= G "ret_rec_arg$b" ;;
                "a$e" ::= G "ret_rec_arg$e") ;;
               CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
               "v" ::= G "ret_arg_k") ;;
              CALL "op_slot" [V "f" + 0, V "f$b", V "f$e", BV.cast 32 (V "v")])) (
            IF (V "md" ==? 128) (
              CALL "op_ext" [V "f" + 0, V "f$b", V "f$e", 1]) (
              WHEN (V "md" ==? 160) (
                (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
                 ("a" ::= G "ret_rec_arg" + 0 ;;
                  "a$b" ::= G "ret_rec_arg$b" ;;
                  "a$e" ::= G "ret_rec_arg$e") ;;
                 CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
                 "v" ::= G "ret_arg_k") ;;
                CALL "op_msh" [V "f" + 0, V "f$b", V "f$e", BV.cast 32 (V "v")])))))) ;;
    RET) ;;
  WHEN (BV.band 32 (V "op") 7 ==? 2 ||? BV.band 32 (V "op") 7 ==? 3) (
    (("$a" ::= V "r" + 800 ;;
      ASSERT (V "r$b" <=? V "r" + 800 &&? V "r" + 800 + 8 <=? V "r$e") ;;
      "h" ::= A "mem" (V "$a") ;;
      "h$b" ::= A "mbase" (V "$a") ;;
      "h$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "h" + 4 ;;
      ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
      "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "e" ::= BV.band 32 (V "e") 1) ;;
    WHEN (V "e" ==? 0) (
      (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
       ("a" ::= G "ret_rec_arg" + 0 ;;
        "a$b" ::= G "ret_rec_arg$b" ;;
        "a$e" ::= G "ret_rec_arg$e") ;;
       CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
       "v" ::= G "ret_arg_k") ;;
      CALL "op_slot" [V "f" + 0, V "f$b", V "f$e", BV.cast 32 (V "v")] ;;
      RET) ;;
    (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
     ("a" ::= G "ret_rec_arg" + 0 ;;
      "a$b" ::= G "ret_rec_arg$b" ;;
      "a$e" ::= G "ret_rec_arg$e") ;;
     CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
     "u" ::= G "ret_arg_r") ;;
    (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 1] ;;
     ("a" ::= G "ret_rec_arg" + 0 ;;
      "a$b" ::= G "ret_rec_arg$b" ;;
      "a$e" ::= G "ret_rec_arg$e") ;;
     CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
     "v" ::= G "ret_arg_k") ;;
    CALL "op_mem" [V "f" + 0, V "f$b", V "f$e", V "u", BV.cast 32 (V "v")] ;;
    CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 2] ;;
    ("a" ::= G "ret_rec_arg" + 0 ;;
     "a$b" ::= G "ret_rec_arg$b" ;;
     "a$e" ::= G "ret_rec_arg$e") ;;
    (CALL "arg_is_k" [V "a" + 0, V "a$b", V "a$e"] ;;
     IF (G "ret_arg_is_k" !=? 0) (
       CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
       CALL "op_imm" [V "f" + 0, V "f$b", V "f$e", G "ret_arg_k"]) (
       CALL "arg_is_r" [V "a" + 0, V "a$b", V "a$e"] ;;
       WHEN (G "ret_arg_is_r" !=? 0) (
         CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
         CALL "op_reg" [V "f" + 0, V "f$b", V "f$e", G "ret_arg_r", 1]))) ;;
    RET) ;;
  WHEN (BV.band 32 (V "op") 7 ==? 5) (
    "i" ::= 0 ;;
    WHILE (V "i" <? V "n") (
      CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", V "i"] ;;
      ("a" ::= G "ret_rec_arg" + 0 ;;
       "a$b" ::= G "ret_rec_arg$b" ;;
       "a$e" ::= G "ret_rec_arg$e") ;;
      CALL "arg_is_k" [V "a" + 0, V "a$b", V "a$e"] ;;
      IF (G "ret_arg_is_k" !=? 0) (
        (("$a" ::= V "r" + 800 ;;
          ASSERT (V "r$b" <=? V "r" + 800 &&? V "r" + 800 + 8 <=? V "r$e") ;;
          "h" ::= A "mem" (V "$a") ;;
          "h$b" ::= A "mbase" (V "$a") ;;
          "h$e" ::= A "mend" (V "$a")) ;;
         ("$a" ::= V "h" + 4 ;;
          ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
          "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         "e" ::= BV.band 32 (V "e") 1) ;;
        IF (BV.band 32 (V "op") 240 ==? 0 ||? V "e" ==? 0 &&? V "i" >=? 1 ||? V "e" !=? 0 &&? V "i" ==? 2) (
          CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
          CALL "op_off" [V "f" + 0, V "f$b", V "f$e", BV.cast 32 (G "ret_arg_k")]) (
          CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
          CALL "op_imm" [V "f" + 0, V "f$b", V "f$e", G "ret_arg_k"])) (
        CALL "arg_is_r" [V "a" + 0, V "a$b", V "a$e"] ;;
        WHEN (G "ret_arg_is_r" !=? 0) (
          CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
          CALL "op_reg" [V "f" + 0, V "f$b", V "f$e", G "ret_arg_r", 1])) ;;
      "i" ::= V "i" + 1) ;;
    RET) ;;
  (("$a" ::= V "r" + 800 ;;
    ASSERT (V "r$b" <=? V "r" + 800 &&? V "r" + 800 + 8 <=? V "r$e") ;;
    "h" ::= A "mem" (V "$a") ;;
    "h$b" ::= A "mbase" (V "$a") ;;
    "h$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" ==? 0) (
    "i" ::= 0 ;;
    WHILE (V "i" <? V "n") (
      CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", V "i"] ;;
      ("a" ::= G "ret_rec_arg" + 0 ;;
       "a$b" ::= G "ret_rec_arg$b" ;;
       "a$e" ::= G "ret_rec_arg$e") ;;
      (CALL "arg_is_k" [V "a" + 0, V "a$b", V "a$e"] ;;
       IF (G "ret_arg_is_k" !=? 0) (
         CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
         CALL "op_imm" [V "f" + 0, V "f$b", V "f$e", G "ret_arg_k"]) (
         CALL "arg_is_r" [V "a" + 0, V "a$b", V "a$e"] ;;
         WHEN (G "ret_arg_is_r" !=? 0) (
           CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
           CALL "op_reg" [V "f" + 0, V "f$b", V "f$e", G "ret_arg_r", 1]))) ;;
      "i" ::= V "i" + 1) ;;
    RET) ;;
  IF (V "n" ==? 1) (
    (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
     ("a" ::= G "ret_rec_arg" + 0 ;;
      "a$b" ::= G "ret_rec_arg$b" ;;
      "a$e" ::= G "ret_rec_arg$e") ;;
     CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
     "u" ::= G "ret_arg_r") ;;
    CALL "op_reg" [V "f" + 0, V "f$b", V "f$e", V "u", BV.bor 32 1 2]) (
    (CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 0] ;;
     ("a" ::= G "ret_rec_arg" + 0 ;;
      "a$b" ::= G "ret_rec_arg$b" ;;
      "a$e" ::= G "ret_rec_arg$e") ;;
     CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
     "u" ::= G "ret_arg_r") ;;
    CALL "op_reg" [V "f" + 0, V "f$b", V "f$e", V "u", BV.bor 32 1 2] ;;
    CALL "rec_arg" [V "r" + 0, V "r$b", V "r$e", 1] ;;
    ("a" ::= G "ret_rec_arg" + 0 ;;
     "a$b" ::= G "ret_rec_arg$b" ;;
     "a$e" ::= G "ret_rec_arg$e") ;;
    CALL "arg_is_k" [V "a" + 0, V "a$b", V "a$e"] ;;
    IF (G "ret_arg_is_k" !=? 0) (
      CALL "arg_k" [V "a" + 0, V "a$b", V "a$e"] ;;
      CALL "op_imm" [V "f" + 0, V "f$b", V "f$e", G "ret_arg_k"]) (
      CALL "arg_is_r" [V "a" + 0, V "a$b", V "a$e"] ;;
      WHEN (G "ret_arg_is_r" !=? 0) (
        CALL "arg_r" [V "a" + 0, V "a$b", V "a$e"] ;;
        CALL "op_reg" [V "f" + 0, V "f$b", V "f$e", G "ret_arg_r", 1])))

def op_textBody : Cmd :=
  ("$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$a" ::= V "r" + 800 ;;
   ASSERT (V "r$b" <=? V "r" + 800 &&? V "r" + 800 + 8 <=? V "r$e") ;;
   "h" ::= A "mem" (V "$a") ;;
   "h$b" ::= A "mbase" (V "$a") ;;
   "h$e" ::= A "mend" (V "$a")) ;;
  IF (V "t" ==? 0) (
    CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
    (CALL "fmt_char" [105] ;;
     CALL "fmt_char" [110] ;;
     CALL "fmt_char" [118] ;;
     CALL "fmt_char" [97] ;;
     CALL "fmt_char" [108] ;;
     CALL "fmt_char" [105] ;;
     CALL "fmt_char" [100] ;;
     SKIP) ;;
    CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
    IF (V "t" ==? 1) (
      ("$a" ::= V "q" + 8 ;;
       ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 1 <=? V "q$e") ;;
       "v" ::= A "mem" (V "$a") + 256 * 0) ;;
      CALL "pf_reg" [V "h" + 0, V "h$b", V "h$e", V "v"] ;;
      ("p" ::= G "ret_pf_reg" + 0 ;;
       "p$b" ::= G "ret_pf_reg$b" ;;
       "p$e" ::= G "ret_pf_reg$e") ;;
      CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
      CALL "fmt_str" [V "p" + 0, V "p$b", V "p$e"] ;;
      CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
      IF (V "t" ==? 2) (
        ("$a" ::= V "q" + 8 ;;
         ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 8 <=? V "q$e") ;;
         "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
        ((CALL "fmt_char" [48] ;;
          CALL "fmt_char" [120] ;;
          SKIP) ;;
         CALL "fmt_num" [V "v", 16, 0, 48]) ;;
        CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
        IF (V "t" ==? 3) (
          ("$a" ::= V "q" + 8 ;;
           ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
           "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
          ((CALL "fmt_char" [43] ;;
            CALL "fmt_char" [48] ;;
            CALL "fmt_char" [120] ;;
            SKIP) ;;
           CALL "fmt_num" [V "v", 16, 0, 48]) ;;
          CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
          IF (V "t" ==? 4) (
            (CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
             (CALL "fmt_char" [91] ;;
              SKIP) ;;
             CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) ;;
            ("$a" ::= V "q" + 8 ;;
             ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
             "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            WHEN (V "b" !=? 0) (
              ("$a" ::= V "q" + 8 ;;
               ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
               "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              CALL "pf_reg" [V "h" + 0, V "h$b", V "h$e", V "b"] ;;
              ("p" ::= G "ret_pf_reg" + 0 ;;
               "p$b" ::= G "ret_pf_reg$b" ;;
               "p$e" ::= G "ret_pf_reg$e") ;;
              CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
              CALL "fmt_str" [V "p" + 0, V "p$b", V "p$e"] ;;
              CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) ;;
            ("$a" ::= V "q" + 12 ;;
             ASSERT (V "q$b" <=? V "q" + 12 &&? V "q" + 12 + 4 <=? V "q$e") ;;
             "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            WHEN (V "v" !=? 0) (
              ("$a" ::= V "q" + 8 ;;
               ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
               "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              WHEN (V "b" !=? 0) (
                CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
                (CALL "fmt_char" [43] ;;
                 SKIP) ;;
                CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) ;;
              ("$a" ::= V "q" + 12 ;;
               ASSERT (V "q$b" <=? V "q" + 12 &&? V "q" + 12 + 4 <=? V "q$e") ;;
               "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
              ((CALL "fmt_char" [48] ;;
                CALL "fmt_char" [120] ;;
                SKIP) ;;
               CALL "fmt_num" [V "v", 16, 0, 48]) ;;
              CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) ;;
            ("$a" ::= V "q" + 8 ;;
             ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
             "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            ("$a" ::= V "q" + 12 ;;
             ASSERT (V "q$b" <=? V "q" + 12 &&? V "q" + 12 + 4 <=? V "q$e") ;;
             "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            WHEN (V "b" ==? 0 &&? V "v" ==? 0) (
              CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
              (CALL "fmt_char" [48] ;;
               CALL "fmt_char" [120] ;;
               CALL "fmt_char" [48] ;;
               SKIP) ;;
              CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) ;;
            CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
            (CALL "fmt_char" [93] ;;
             SKIP) ;;
            CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
            IF (V "t" ==? 5) (
              ("$a" ::= V "q" + 8 ;;
               ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
               "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
              ((CALL "fmt_char" [109] ;;
                CALL "fmt_char" [91] ;;
                CALL "fmt_char" [48] ;;
                CALL "fmt_char" [120] ;;
                SKIP) ;;
               CALL "fmt_num" [V "v", 16, 0, 48] ;;
               CALL "fmt_char" [93] ;;
               SKIP) ;;
              CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
              IF (V "t" ==? 6) (
                ("$a" ::= V "q" + 8 ;;
                 ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
                 "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
                ((CALL "fmt_char" [52] ;;
                  CALL "fmt_char" [42] ;;
                  CALL "fmt_char" [40] ;;
                  CALL "fmt_char" [91] ;;
                  CALL "fmt_char" [48] ;;
                  CALL "fmt_char" [120] ;;
                  SKIP) ;;
                 CALL "fmt_num" [V "v", 16, 0, 48] ;;
                 CALL "fmt_char" [93] ;;
                 CALL "fmt_char" [38] ;;
                 CALL "fmt_char" [48] ;;
                 CALL "fmt_char" [120] ;;
                 CALL "fmt_char" [102] ;;
                 CALL "fmt_char" [41] ;;
                 SKIP) ;;
                CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
                WHEN (V "t" ==? 7) (
                  ("$a" ::= V "q" + 8 ;;
                   ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
                   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                  WHEN (V "v" ==? 1) (
                    CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
                    (CALL "fmt_char" [35] ;;
                     CALL "fmt_char" [108] ;;
                     CALL "fmt_char" [101] ;;
                     CALL "fmt_char" [110] ;;
                     SKIP) ;;
                    CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"])))))))))

def pf_printBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [248] ;;
   ("o" ::= G "ret_alloca" + 0 ;;
    "o$b" ::= G "ret_alloca$b" ;;
    "o$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [104] ;;
   ("f" ::= G "ret_alloca" + 0 ;;
    "f$b" ::= G "ret_alloca$b" ;;
    "f$e" ::= G "ret_alloca$e") ;;
   ("z" ::= 0 ;;
    "z$b" ::= 0 ;;
    "z$e" ::= 0) ;;
   ("$v" ::= V "z" ;;
    "$a" ::= V "o" + 240 ;;
    ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
    "mend"⟦V "$a"⟧ ::= V "z$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$a" ::= V "r" + 800 ;;
    ASSERT (V "r$b" <=? V "r" + 800 &&? V "r" + 800 + 8 <=? V "r$e") ;;
    "h" ::= A "mem" (V "$a") ;;
    "h$b" ::= A "mbase" (V "$a") ;;
    "h$e" ::= A "mend" (V "$a")) ;;
   CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
   CALL "pf_id" [V "h" + 0, V "h$b", V "h$e", V "o" + 0, V "o$b", V "o$e", G "ret_rec_code"] ;;
   ("$a" ::= V "o" + 0 ;;
    ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
    "i" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   CALL "rec_set_pub" [V "r" + 0, V "r$b", V "r$e", V "i"] ;;
   ("$a" ::= V "r" + 800 ;;
    ASSERT (V "r$b" <=? V "r" + 800 &&? V "r" + 800 + 8 <=? V "r$e") ;;
    "h" ::= A "mem" (V "$a") ;;
    "h$b" ::= A "mbase" (V "$a") ;;
    "h$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "o" + 0 ;;
    ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
    "i" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   CALL "pf_name" [V "h" + 0, V "h$b", V "h$e", V "i"] ;;
   ("p" ::= G "ret_pf_name" + 0 ;;
    "p$b" ::= G "ret_pf_name$b" ;;
    "p$e" ::= G "ret_pf_name$e") ;;
   (CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
    CALL "fmt_str" [V "p" + 0, V "p$b", V "p$e"] ;;
    CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) ;;
   CALL "ops_of" [V "r" + 0, V "r$b", V "r$e", V "f" + 0, V "f$b", V "f$e"] ;;
   "i" ::= 0 ;;
   ("$a" ::= V "f" + 0 ;;
    ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHILE (V "i" <? V "n") (
     IF (V "i" ==? 0) (
       CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
       (CALL "fmt_char" [9] ;;
        SKIP) ;;
       CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
       CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
       (CALL "fmt_char" [44] ;;
        CALL "fmt_char" [32] ;;
        SKIP) ;;
       CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) ;;
     ("$a" ::= V "f" + 8 ;;
      "$v" ::= 96 ;;
      ASSERT (V "$v" >=? 0 &&? V "f$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "f$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("q" ::= V "q" + 24 * V "i" ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     CALL "op_text" [V "r" + 0, V "r$b", V "r$e", V "O" + 0, V "O$b", V "O$e", V "q" + 0, V "q$b", V "q$e"] ;;
     "i" ::= V "i" + 1 ;;
     "$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "n" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "o" + 240 ;;
    ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
    "x" ::= A "mem" (V "$a") ;;
    "x$b" ::= A "mbase" (V "$a") ;;
    "x$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "x" !=? 0) (
     ("$a" ::= V "r" + 784 ;;
      ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
      "o" ::= A "mem" (V "$a") ;;
      "o$b" ::= A "mbase" (V "$a") ;;
      "o$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "o" + 240 ;;
      ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
      "x" ::= A "mem" (V "$a") ;;
      "x$b" ::= A "mbase" (V "$a") ;;
      "x$e" ::= A "mend" (V "$a")) ;;
     ("x" ::= V "x" + 96 ;;
      "x$b" ::= V "x$b" ;;
      "x$e" ::= V "x$e") ;;
     CALL "memcpy" [V "x" + 0, V "x$b", V "x$e", V "f" + 0, V "f$b", V "f$e", 104])) ;;
  G "stk_top" ::= V "$sp"

def sort_uniqBody : Cmd :=
  "j" ::= 0 ;;
  WHILE (V "j" <? V "n") (
    "m" ::= V "j" ;;
    "i" ::= V "j" + 1 ;;
    WHILE (V "i" <? V "n") (
      ("$a" ::= V "arr" + 2 * V "i" ;;
       ASSERT (V "arr$b" <=? V "arr" + 2 * V "i" &&? V "arr" + 2 * V "i" + 2 <=? V "arr$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "arr" + 2 * V "m" ;;
       ASSERT (V "arr$b" <=? V "arr" + 2 * V "m" &&? V "arr" + 2 * V "m" + 2 <=? V "arr$e") ;;
       "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "a" <? V "b") ("m" ::= V "i") ;;
      "i" ::= V "i" + 1) ;;
    "t" ::= 0 ;;
    WHEN (V "j" !=? 0) (
      ("$a" ::= V "arr" + 2 * V "m" ;;
       ASSERT (V "arr$b" <=? V "arr" + 2 * V "m" &&? V "arr" + 2 * V "m" + 2 <=? V "arr$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "arr" + 2 * (V "j" - 1) ;;
       ASSERT (V "arr$b" <=? V "arr" + 2 * (V "j" - 1) &&? V "arr" + 2 * (V "j" - 1) + 2 <=? V "arr$e") ;;
       "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "a" ==? V "b") ("t" ::= 1)) ;;
    IF (V "t" ==? 1) (
      ("$a" ::= V "arr" + 2 * (V "n" - 1) ;;
       ASSERT (V "arr$b" <=? V "arr" + 2 * (V "n" - 1) &&? V "arr" + 2 * (V "n" - 1) + 2 <=? V "arr$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= V "a" ;;
       "$a" ::= V "arr" + 2 * V "m" ;;
       ASSERT (V "arr$b" <=? V "arr" + 2 * V "m" &&? V "arr" + 2 * V "m" + 2 <=? V "arr$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      "n" ::= BV.sub 8 (V "n") 1) (
      ("$a" ::= V "arr" + 2 * V "m" ;;
       ASSERT (V "arr$b" <=? V "arr" + 2 * V "m" &&? V "arr" + 2 * V "m" + 2 <=? V "arr$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "arr" + 2 * V "j" ;;
       ASSERT (V "arr$b" <=? V "arr" + 2 * V "j" &&? V "arr" + 2 * V "j" + 2 <=? V "arr$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= V "a" ;;
       "$a" ::= V "arr" + 2 * V "m" ;;
       ASSERT (V "arr$b" <=? V "arr" + 2 * V "m" &&? V "arr" + 2 * V "m" + 2 <=? V "arr$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      "$v" ::= V "t" ;;
      "$a" ::= V "arr" + 2 * V "j" ;;
      ASSERT (V "arr$b" <=? V "arr" + 2 * V "j" &&? V "arr" + 2 * V "j" + 2 <=? V "arr$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
    "j" ::= V "j" + 1) ;;
  "$v" ::= V "n" ;;
  "$a" ::= V "nn" + 0 ;;
  ASSERT (V "nn$b" <=? V "nn" + 0 &&? V "nn" + 0 + 1 <=? V "nn$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def pf_rlistBody : Cmd :=
  ("$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("f" ::= V "x" + 96 ;;
   "f$b" ::= V "x$b" ;;
   "f$e" ::= V "x$e") ;;
  ("$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "x" + 40 ;;
   ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
   "nr" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "x" + 82 ;;
   ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
   "nw" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "x" + 0 ;;
   "$v" ::= 40 ;;
   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  CALL "memcpy" [V "rd" + 0, V "rd$b", V "rd$e", V "q" + 0, V "q$b", V "q$e", 2 * V "nr"] ;;
  ("$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "x" + 42 ;;
   "$v" ::= 40 ;;
   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  CALL "memcpy" [V "wr" + 0, V "wr$b", V "wr$e", V "q" + 0, V "q$b", V "q$e", 2 * V "nw"] ;;
  "i" ::= 0 ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "i" <? V "n") (
    ("$a" ::= V "f" + 8 ;;
     "$v" ::= 96 ;;
     ASSERT (V "$v" >=? 0 &&? V "f$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "f$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("q" ::= V "q" + 24 * V "i" ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    ("$a" ::= V "q" + 0 ;;
     ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "t" ==? 1) (
      ("$a" ::= V "q" + 16 ;;
       ASSERT (V "q$b" <=? V "q" + 16 &&? V "q" + 16 + 1 <=? V "q$e") ;;
       "ac" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (BV.band 32 (V "ac") 1 !=? 0) (
        ("$a" ::= V "q" + 8 ;;
         ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 1 <=? V "q$e") ;;
         "v" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= V "v" ;;
         "$a" ::= V "rd" + 2 * V "nr" ;;
         ASSERT (V "rd$b" <=? V "rd" + 2 * V "nr" &&? V "rd" + 2 * V "nr" + 2 <=? V "rd$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        "nr" ::= BV.add 8 (V "nr") 1) ;;
      ("$a" ::= V "q" + 16 ;;
       ASSERT (V "q$b" <=? V "q" + 16 &&? V "q" + 16 + 1 <=? V "q$e") ;;
       "ac" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (BV.band 32 (V "ac") 2 !=? 0) (
        ("$a" ::= V "q" + 8 ;;
         ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 1 <=? V "q$e") ;;
         "v" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= V "v" ;;
         "$a" ::= V "wr" + 2 * V "nw" ;;
         ASSERT (V "wr$b" <=? V "wr" + 2 * V "nw" &&? V "wr" + 2 * V "nw" + 2 <=? V "wr$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        "nw" ::= BV.add 8 (V "nw") 1)) ;;
    WHEN (V "t" ==? 4) (
      ("$a" ::= V "q" + 8 ;;
       ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
       "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "v" !=? 0) (
        ("$a" ::= V "q" + 8 ;;
         ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
         "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$v" ::= V "v" ;;
         "$a" ::= V "rd" + 2 * V "nr" ;;
         ASSERT (V "rd$b" <=? V "rd" + 2 * V "nr" &&? V "rd" + 2 * V "nr" + 2 <=? V "rd$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        "nr" ::= BV.add 8 (V "nr") 1)) ;;
    "i" ::= V "i" + 1 ;;
    "$a" ::= V "f" + 0 ;;
    ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  CALL "sort_uniq" [V "rd" + 0, V "rd$b", V "rd$e", V "nr", V "nrd" + 0, V "nrd$b", V "nrd$e"] ;;
  CALL "sort_uniq" [V "wr" + 0, V "wr$b", V "wr$e", V "nw", V "nwr" + 0, V "nwr$b", V "nwr$e"]

/-- The registers an instruction of a packet-filter set reads and writes: up to eight instructions decoded one after the
other from the input, as in task `memsafe_1022`; after each success its
public id, group and implicit registers (`pf_id`), its text (`pf_print`,
which fills the operands of the detail record), then with the detail
option the registers it accesses (`pf_rlist`), into two lists of 64.

The input's first byte: bit 0 the extended mode, bit 1 big-endian input,
bit 2 the detail option. The harness logs what task `memsafe_1155` and
task `memsafe_1313` log, then the two lists, each count first. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_nl" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar), ("h_n" : GVar), ("h_i" : GVar), ("h_k" : GVar), ("h_v" : GVar), ("h_empty" : GVar), ("h_h" : GVar), ("h_h$b" : GVar), ("h_h$e" : GVar), ("h_o" : GVar), ("h_o$b" : GVar), ("h_o$e" : GVar), ("h_x" : GVar), ("h_x$b" : GVar), ("h_x$e" : GVar), ("h_r" : GVar), ("h_r$b" : GVar), ("h_r$e" : GVar), ("h_off" : GVar), ("h_cnt" : GVar), ("h_go" : GVar), ("h_s" : GVar), ("h_sel" : GVar), ("h_det" : GVar), ("h_mode" : GVar), ("h_sz" : GVar), ("h_sz$b" : GVar), ("h_sz$e" : GVar), ("h_ss" : GVar), ("h_ss$b" : GVar), ("h_ss$e" : GVar), ("ret_rec_code" : GVar), ("ret_rec_pub" : GVar), ("ret_rec_nargs" : GVar), ("ret_arg_used" : GVar), ("ret_arg_is_r" : GVar), ("ret_arg_is_k" : GVar), ("ret_arg_r" : GVar), ("ret_arg_k" : GVar), ("ret_rec_arg" : GVar), ("ret_rec_arg$b" : GVar), ("ret_rec_arg$e" : GVar), ("ret_spare_r" : GVar), ("ret_spare_r$b" : GVar), ("ret_spare_r$e" : GVar), ("ret_spare_k" : GVar), ("ret_spare_k$b" : GVar), ("ret_spare_k$e" : GVar), ("ret_name_of" : GVar), ("ret_name_of$b" : GVar), ("ret_name_of$e" : GVar), ("f_room" : GVar), ("f_cnt" : GVar), ("f_dst" : GVar), ("f_dst$b" : GVar), ("f_dst$e" : GVar), ("ret_in16" : GVar), ("ret_in32" : GVar), ("ret_dec_load" : GVar), ("ret_dec_store" : GVar), ("ret_dec_alu" : GVar), ("ret_dec_jump" : GVar), ("ret_dec_ret" : GVar), ("ret_dec_misc" : GVar), ("ret_dec_one" : GVar), ("ret_pf_decode" : GVar), ("ret_unit_make" : GVar), ("ret_unit_make$b" : GVar), ("ret_unit_make$e" : GVar), ("ret_take_classic" : GVar), ("ret_take_classic$b" : GVar), ("ret_take_classic$e" : GVar), ("ret_take_wide" : GVar), ("ret_take_wide$b" : GVar), ("ret_take_wide$e" : GVar), ("ret_id_load" : GVar), ("ret_id_store" : GVar), ("ret_id_alu" : GVar), ("ret_id_jump" : GVar), ("g_names" : GVar), ("g_names$b" : GVar), ("g_names$e" : GVar), ("g_rn" : GVar), ("g_rn$b" : GVar), ("g_rn$e" : GVar), ("g_t" : GVar), ("g_t$b" : GVar), ("g_t$e" : GVar), ("g_ld" : GVar), ("g_ld$b" : GVar), ("g_ld$e" : GVar), ("g_ldx" : GVar), ("g_ldx$b" : GVar), ("g_ldx$e" : GVar), ("g_st" : GVar), ("g_st$b" : GVar), ("g_st$e" : GVar), ("g_stx" : GVar), ("g_stx$b" : GVar), ("g_stx$e" : GVar), ("g_ra" : GVar), ("g_ra$b" : GVar), ("g_ra$e" : GVar), ("g_rx" : GVar), ("g_rx$b" : GVar), ("g_rx$e" : GVar), ("ret_pf_name" : GVar), ("ret_pf_name$b" : GVar), ("ret_pf_name$e" : GVar), ("ret_pf_reg" : GVar), ("ret_pf_reg$b" : GVar), ("ret_pf_reg$e" : GVar), ("ret_op_next" : GVar), ("ret_op_next$b" : GVar), ("ret_op_next$e" : GVar), ("h_rd" : GVar), ("h_rd$b" : GVar), ("h_rd$e" : GVar), ("h_wr" : GVar), ("h_wr$b" : GVar), ("h_wr$e" : GVar), ("h_nrd" : GVar), ("h_nrd$b" : GVar), ("h_nrd$e" : GVar), ("h_nwr" : GVar), ("h_nwr$b" : GVar), ("h_nwr$e" : GVar)]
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
    (("rec_reset", proc ["r", "r$b", "r$e"] ["i", "q", "q$b", "q$e", "$a", "$v"] rec_resetBody) : PName × Proc),
    (("rec_empty", proc ["r", "r$b", "r$e"] ["$a", "$v"] rec_emptyBody) : PName × Proc),
    (("rec_set_code", proc ["r", "r$b", "r$e", "v"] ["$a", "$v"] rec_set_codeBody) : PName × Proc),
    (("rec_code", proc ["r", "r$b", "r$e"] ["v", "$a", "$v"] rec_codeBody) : PName × Proc),
    (("emit_r", proc ["r", "r$b", "r$e", "v"] ["n", "q", "q$b", "q$e", "o", "o$b", "o$e", "$a", "$v"] emit_rBody) : PName × Proc),
    (("emit_k", proc ["r", "r$b", "r$e", "v"] ["n", "q", "q$b", "q$e", "o", "o$b", "o$e", "$a", "$v"] emit_kBody) : PName × Proc),
    (("name_of", proc ["map", "map$b", "map$e", "k", "id"] ["i", "v", "$a", "$v"] name_ofBody) : PName × Proc),
    (("rec_set_pub", proc ["r", "r$b", "r$e", "v"] ["$a", "$v"] rec_set_pubBody) : PName × Proc),
    (("rec_arg", proc ["r", "r$b", "r$e", "i"] ["q", "q$b", "q$e", "$a", "$v"] rec_argBody) : PName × Proc),
    (("rec_nargs", proc ["r", "r$b", "r$e"] ["v", "$a", "$v"] rec_nargsBody) : PName × Proc),
    (("arg_is_r", proc ["a", "a$b", "a$e"] ["v", "$a", "$v"] arg_is_rBody) : PName × Proc),
    (("arg_is_k", proc ["a", "a$b", "a$e"] ["v", "$a", "$v"] arg_is_kBody) : PName × Proc),
    (("arg_r", proc ["a", "a$b", "a$e"] ["v", "$a", "$v"] arg_rBody) : PName × Proc),
    (("arg_k", proc ["a", "a$b", "a$e"] ["v", "$a", "$v"] arg_kBody) : PName × Proc),
    (("ss_init", proc ["ss", "ss$b", "ss$e"] ["$a", "$v"] ss_initBody) : PName × Proc),
    (("fmt_begin", proc ["ss", "ss$b", "ss$e"] ["ix", "q", "q$b", "q$e", "$a", "$v"] fmt_beginBody) : PName × Proc),
    (("fmt_char", proc ["c"] ["$a", "$v"] fmt_charBody) : PName × Proc),
    (("fmt_end", proc ["ss", "ss$b", "ss$e"] ["ix", "$a", "$v"] fmt_endBody) : PName × Proc),
    (("fmt_str", proc ["s", "s$b", "s$e"] ["i", "c", "$a", "$v"] fmt_strBody) : PName × Proc),
    (("fmt_num", proc ["v", "b", "w", "pad"] ["nd", "p", "d", "$a", "$v"] fmt_numBody) : PName × Proc),
    (("in16", proc ["h", "h$b", "h$e", "code", "code$b", "code$e"] ["m", "a", "b", "$a", "$v"] in16Body) : PName × Proc),
    (("in32", proc ["h", "h$b", "h$e", "code", "code$b", "code$e"] ["m", "a", "b", "$a", "$v"] in32Body) : PName × Proc),
    (("unit_make", proc ["n"] ["u", "u$b", "u$e", "$a", "$v"] unit_makeBody) : PName × Proc),
    (("take_classic", proc ["h", "h$b", "h$e", "code", "code$b", "code$e", "n"] ["c", "u", "u$b", "u$e", "$a", "$v"] take_classicBody) : PName × Proc),
    (("take_wide", proc ["h", "h$b", "h$e", "code", "code$b", "code$e", "n"] ["c", "op", "lo", "u", "u$b", "u$e", "$a", "$v"] take_wideBody) : PName × Proc),
    (("dec_load", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["e", "op", "k", "x", "md", "$a", "$v"] dec_loadBody) : PName × Proc),
    (("dec_store", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["e", "op", "k", "x", "$a", "$v"] dec_storeBody) : PName × Proc),
    (("dec_alu", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["e", "op", "k", "x", "c", "$a", "$v"] dec_aluBody) : PName × Proc),
    (("dec_jump", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["e", "op", "k", "x", "t", "$a", "$v"] dec_jumpBody) : PName × Proc),
    (("dec_ret", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["op", "k", "v", "$a", "$v"] dec_retBody) : PName × Proc),
    (("dec_misc", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["op", "v", "$a", "$v"] dec_miscBody) : PName × Proc),
    (("dec_one", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["op", "c", "e", "o", "o$b", "o$e", "x", "x$b", "x$e", "$a", "$v"] dec_oneBody) : PName × Proc),
    (("pf_decode", proc [("h" : Var), ("h$b" : Var), ("h$e" : Var), ("code" : Var), ("code$b" : Var), ("code$e" : Var), ("n" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("size" : Var), ("size$b" : Var), ("size$e" : Var), ("at" : Var), ("aux" : Var), ("aux$b" : Var), ("aux$e" : Var)] ["e", "s", "u", "u$b", "u$e", "$a", "$v"] pf_decodeBody) : PName × Proc),
    (("id_load", proc ["op"] ["s", "$a", "$v"] id_loadBody) : PName × Proc),
    (("id_store", proc ["op"] ["s", "$a", "$v"] id_storeBody) : PName × Proc),
    (("id_alu", proc ["op"] ["s", "t", "$a", "$v"] id_aluBody) : PName × Proc),
    (("id_jump", proc ["op"] ["s", "$a", "$v"] id_jumpBody) : PName × Proc),
    (("rg_note", proc ["h", "h$b", "h$e", "x", "x$b", "x$e", "id", "op"] ["e", "c", "m", "q", "q$b", "q$e", "$a", "$v"] rg_noteBody) : PName × Proc),
    (("pf_id", proc ["h", "h$b", "h$e", "o", "o$b", "o$e", "op"] ["id", "g", "e", "m", "c", "x", "x$b", "x$e", "q", "q$b", "q$e", "$a", "$v"] pf_idBody) : PName × Proc),
    (("pf_name", proc ["h", "h$b", "h$e", "id"] ["e", "$a", "$v"] pf_nameBody) : PName × Proc),
    (("pf_reg", proc ["h", "h$b", "h$e", "v"] ["e", "q", "q$b", "q$e", "$a", "$v"] pf_regBody) : PName × Proc),
    (("op_next", proc ["f", "f$b", "f$e"] ["c", "q", "q$b", "q$e", "$a", "$v"] op_nextBody) : PName × Proc),
    (("op_reg", proc ["f", "f$b", "f$e", "v", "ac"] ["q", "q$b", "q$e", "$a", "$v"] op_regBody) : PName × Proc),
    (("op_imm", proc ["f", "f$b", "f$e", "v"] ["q", "q$b", "q$e", "$a", "$v"] op_immBody) : PName × Proc),
    (("op_off", proc ["f", "f$b", "f$e", "v"] ["q", "q$b", "q$e", "$a", "$v"] op_offBody) : PName × Proc),
    (("op_mem", proc ["f", "f$b", "f$e", "b", "v"] ["q", "q$b", "q$e", "$a", "$v"] op_memBody) : PName × Proc),
    (("op_slot", proc ["f", "f$b", "f$e", "v"] ["q", "q$b", "q$e", "$a", "$v"] op_slotBody) : PName × Proc),
    (("op_msh", proc ["f", "f$b", "f$e", "v"] ["q", "q$b", "q$e", "$a", "$v"] op_mshBody) : PName × Proc),
    (("op_ext", proc ["f", "f$b", "f$e", "v"] ["q", "q$b", "q$e", "$a", "$v"] op_extBody) : PName × Proc),
    (("ops_of", proc ["r", "r$b", "r$e", "f", "f$b", "f$e"] ["op", "n", "i", "e", "md", "u", "v", "a", "a$b", "a$e", "h", "h$b", "h$e", "$a", "$v"] ops_ofBody) : PName × Proc),
    (("op_text", proc ["r", "r$b", "r$e", "O", "O$b", "O$e", "q", "q$b", "q$e"] ["t", "v", "b", "h", "h$b", "h$e", "p", "p$b", "p$e", "$a", "$v"] op_textBody) : PName × Proc),
    (("pf_print", proc ["r", "r$b", "r$e", "O", "O$b", "O$e", "aux", "aux$b", "aux$e"] [("i" : Var), ("n" : Var), ("c" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("f" : Var), ("f$b" : Var), ("f$e" : Var), ("h" : Var), ("h$b" : Var), ("h$e" : Var), ("p" : Var), ("p$b" : Var), ("p$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] pf_printBody) : PName × Proc),
    (("sort_uniq", proc ["arr", "arr$b", "arr$e", "n", "nn", "nn$b", "nn$e"] ["i", "j", "m", "t", "a", "b", "$a", "$v"] sort_uniqBody) : PName × Proc),
    (("pf_rlist", proc ["o", "o$b", "o$e", "rd", "rd$b", "rd$e", "nrd", "nrd$b", "nrd$e", "wr", "wr$b", "wr$e", "nwr", "nwr$b", "nwr$e"] [("nr" : Var), ("nw" : Var), ("i" : Var), ("n" : Var), ("t" : Var), ("v" : Var), ("ac" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("f" : Var), ("f$b" : Var), ("f$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("$a" : Var), ("$v" : Var)] pf_rlistBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `65536` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 65536 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T1384
