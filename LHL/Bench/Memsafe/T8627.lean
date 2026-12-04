/-
  memsafe benchmark `memsafe_8627`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8627Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8627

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
   G "h_kind" ::= 0 ;;
   WHEN (G "$n" >=? 1) (
     G "h_kind" ::= 1 ;;
     (CALL "calloc" [1, 6048] ;;
      ("s" ::= G "ret_calloc" + 0 ;;
       "s$b" ::= G "ret_calloc$b" ;;
       "s$e" ::= G "ret_calloc$e") ;;
      ("$v" ::= 1 ;;
       "$a" ::= V "s" + 13 ;;
       ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 1 ;;
       "$a" ::= V "s" + 14 ;;
       ASSERT (V "s$b" <=? V "s" + 14 &&? V "s" + 14 + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 131082 ;;
       "$a" ::= V "s" + 16 ;;
       ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 4 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$v" ::= 16777215 ;;
       "$a" ::= V "s" + 20 ;;
       ASSERT (V "s$b" <=? V "s" + 20 &&? V "s" + 20 + 4 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$v" ::= 33685514 ;;
       "$a" ::= V "s" + 24 ;;
       ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 4 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$v" ::= 1500 ;;
       "$a" ::= V "s" + 144 ;;
       ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$v" ::= 1500 ;;
       "$a" ::= V "s" + 148 ;;
       ASSERT (V "s$b" <=? V "s" + 148 &&? V "s" + 148 + 4 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("cf" ::= V "s" + 168 ;;
       "cf$b" ::= V "s$b" ;;
       "cf$e" ::= V "s$e") ;;
      ("$v" ::= V "cf" ;;
       "$a" ::= V "s" + (168 + 8) ;;
       ASSERT (V "s$b" <=? V "s" + (168 + 8) &&? V "s" + (168 + 8) + 8 <=? V "s$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
       "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$v" ::= V "cf" ;;
       "$a" ::= V "s" + 168 ;;
       ASSERT (V "s$b" <=? V "s" + 168 &&? V "s" + 168 + 8 <=? V "s$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
       "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("cf" ::= V "s" + 184 ;;
       "cf$b" ::= V "s$b" ;;
       "cf$e" ::= V "s$e") ;;
      ("$v" ::= V "cf" ;;
       "$a" ::= V "s" + (184 + 8) ;;
       ASSERT (V "s$b" <=? V "s" + (184 + 8) &&? V "s" + (184 + 8) + 8 <=? V "s$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
       "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$v" ::= V "cf" ;;
       "$a" ::= V "s" + 184 ;;
       ASSERT (V "s$b" <=? V "s" + 184 &&? V "s" + 184 + 8 <=? V "s$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
       "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("cf" ::= V "s" + 248 ;;
       "cf$b" ::= V "s$b" ;;
       "cf$e" ::= V "s$e") ;;
      ("$v" ::= V "cf" ;;
       "$a" ::= V "s" + (248 + 8) ;;
       ASSERT (V "s$b" <=? V "s" + (248 + 8) &&? V "s" + (248 + 8) + 8 <=? V "s$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
       "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      "$v" ::= V "cf" ;;
      "$a" ::= V "s" + 248 ;;
      ASSERT (V "s$b" <=? V "s" + 248 &&? V "s" + 248 + 8 <=? V "s$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
      "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     CALL "calloc" [6, 8] ;;
     (G "h_lg" ::= G "ret_calloc" + 0 ;;
      G "h_lg$b" ::= G "ret_calloc$b" ;;
      G "h_lg$e" ::= G "ret_calloc$e") ;;
     CALL "calloc" [1, 104] ;;
     ("t" ::= G "ret_calloc" + 0 ;;
      "t$b" ::= G "ret_calloc$b" ;;
      "t$e" ::= G "ret_calloc$e") ;;
     ("$v" ::= V "t" ;;
      "$a" ::= V "s" + 6008 ;;
      ASSERT (V "s$b" <=? V "s" + 6008 &&? V "s" + 6008 + 8 <=? V "s$e") ;;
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
     ("$v" ::= 254 ;;
      "$a" ::= V "s" + 48 ;;
      ASSERT (V "s$b" <=? V "s" + 48 &&? V "s" + 48 + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 192 ;;
      "$a" ::= V "s" + (48 + 1) ;;
      ASSERT (V "s$b" <=? V "s" + (48 + 1) &&? V "s" + (48 + 1) + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 2 ;;
      "$a" ::= V "s" + (48 + 15) ;;
      ASSERT (V "s$b" <=? V "s" + (48 + 15) &&? V "s" + (48 + 15) + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 254 ;;
      "$a" ::= V "s" + 76 ;;
      ASSERT (V "s$b" <=? V "s" + 76 &&? V "s" + 76 + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 192 ;;
      "$a" ::= V "s" + (76 + 1) ;;
      ASSERT (V "s$b" <=? V "s" + (76 + 1) &&? V "s" + (76 + 1) + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 3 ;;
      "$a" ::= V "s" + (76 + 15) ;;
      ASSERT (V "s$b" <=? V "s" + (76 + 15) &&? V "s" + (76 + 15) + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (BV.band 8 (V "a") 1 !=? 0) (
       CALL "malloc" [13] ;;
       ("t" ::= G "ret_malloc" + 0 ;;
        "t$b" ::= G "ret_malloc$b" ;;
        "t$e" ::= G "ret_malloc$e") ;;
       ("$v" ::= 101 ;;
        "$a" ::= V "t" + (0 + 0) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 0) &&? V "t" + (0 + 0) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 102 ;;
        "$a" ::= V "t" + (0 + 1) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 1) &&? V "t" + (0 + 1) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 105 ;;
        "$a" ::= V "t" + (0 + 2) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 2) &&? V "t" + (0 + 2) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 47 ;;
        "$a" ::= V "t" + (0 + 3) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 3) &&? V "t" + (0 + 3) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 98 ;;
        "$a" ::= V "t" + (0 + 4) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 4) &&? V "t" + (0 + 4) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 111 ;;
        "$a" ::= V "t" + (0 + 5) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 5) &&? V "t" + (0 + 5) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 111 ;;
        "$a" ::= V "t" + (0 + 6) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 6) &&? V "t" + (0 + 6) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 116 ;;
        "$a" ::= V "t" + (0 + 7) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 7) &&? V "t" + (0 + 7) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 46 ;;
        "$a" ::= V "t" + (0 + 8) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 8) &&? V "t" + (0 + 8) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 105 ;;
        "$a" ::= V "t" + (0 + 9) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 9) &&? V "t" + (0 + 9) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 109 ;;
        "$a" ::= V "t" + (0 + 10) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 10) &&? V "t" + (0 + 10) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 103 ;;
        "$a" ::= V "t" + (0 + 11) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 11) &&? V "t" + (0 + 11) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 0 ;;
        "$a" ::= V "t" + (0 + 12) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 12) &&? V "t" + (0 + 12) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       SKIP) (
       CALL "malloc" [6] ;;
       ("t" ::= G "ret_malloc" + 0 ;;
        "t$b" ::= G "ret_malloc$b" ;;
        "t$e" ::= G "ret_malloc$e") ;;
       ("$v" ::= 112 ;;
        "$a" ::= V "t" + (0 + 0) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 0) &&? V "t" + (0 + 0) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 120 ;;
        "$a" ::= V "t" + (0 + 1) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 1) &&? V "t" + (0 + 1) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 101 ;;
        "$a" ::= V "t" + (0 + 2) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 2) &&? V "t" + (0 + 2) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 46 ;;
        "$a" ::= V "t" + (0 + 3) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 3) &&? V "t" + (0 + 3) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 48 ;;
        "$a" ::= V "t" + (0 + 4) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 4) &&? V "t" + (0 + 4) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 0 ;;
        "$a" ::= V "t" + (0 + 5) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 5) &&? V "t" + (0 + 5) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       SKIP) ;;
     ("$v" ::= V "t" ;;
      "$a" ::= V "s" + 416 ;;
      ASSERT (V "s$b" <=? V "s" + 416 &&? V "s" + 416 + 8 <=? V "s$e") ;;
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
     (CALL "alloca" [28] ;;
      "cl" ::= G "ret_alloca" + 0 ;;
      "cl$b" ::= G "ret_alloca$b" ;;
      "cl$e" ::= G "ret_alloca$e") ;;
     CALL "memset" [V "cl" + 0, V "cl$b", V "cl$e", 0, 28] ;;
     ("$v" ::= 254 ;;
      "$a" ::= V "cl" + 8 ;;
      ASSERT (V "cl$b" <=? V "cl" + 8 &&? V "cl" + 8 + 1 <=? V "cl$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 128 ;;
      "$a" ::= V "cl" + (8 + 1) ;;
      ASSERT (V "cl$b" <=? V "cl" + (8 + 1) &&? V "cl" + (8 + 1) + 1 <=? V "cl$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 1 ;;
      "$a" ::= V "cl" + (8 + 15) ;;
      ASSERT (V "cl$b" <=? V "cl" + (8 + 15) &&? V "cl" + (8 + 15) + 1 <=? V "cl$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 546 255) 8) (BV.lshr 16 (BV.band 16 546 65280) 8) ;;
      "$a" ::= V "cl" + 2 ;;
      ASSERT (V "cl$b" <=? V "cl" + 2 &&? V "cl" + 2 + 2 <=? V "cl$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     CALL "pb_get" [V "s" + 0, V "s$b", V "s$e"] ;;
     ("m" ::= G "ret_pb_get" + 0 ;;
      "m$b" ::= G "ret_pb_get$b" ;;
      "m$e" ::= G "ret_pb_get$e") ;;
     "k" ::= G "$n" - 1 ;;
     WHEN (V "k" >? 1500) ("k" ::= 1500) ;;
     ("$a" ::= V "m" + 48 ;;
      ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     ("y" ::= G "$in" + 1 ;;
      "y$b" ::= G "$in$b" ;;
      "y$e" ::= G "$in$e") ;;
     CALL "memcpy" [V "d" + 0, V "d$b", V "d$e", V "y" + 0, V "y$b", V "y$e", V "k"] ;;
     ("$v" ::= V "k" ;;
      "$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     CALL "cfg6_input" [V "cl" + 0, V "cl$b", V "cl$e", V "m" + 0, V "m$b", V "m$e"] ;;
     CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"])) ;;
  G "stk_top" ::= V "$sp"

def pb_getBody : Cmd :=
  "fl" ::= 0 ;;
  ("$a" ::= V "s" + 168 ;;
   ASSERT (V "s$b" <=? V "s" + 168 &&? V "s" + 168 + 8 <=? V "s$e") ;;
   "f" ::= A "mem" (V "$a") ;;
   "f$b" ::= A "mbase" (V "$a") ;;
   "f$e" ::= A "mend" (V "$a")) ;;
  IF (V "f" ==? V "s" + 168) (
    (("$a" ::= V "s" + 144 ;;
      ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
      "mtu" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "mtu" >=? 2147483648) ("mtu" ::= V "mtu" - 4294967296)) ;;
    CALL "g_alloc" [BV.add 64 160 (BV.cast 64 (V "mtu"))] ;;
    ("m" ::= G "ret_g_alloc" + 0 ;;
     "m$b" ::= G "ret_g_alloc$b" ;;
     "m$e" ::= G "ret_g_alloc$e") ;;
    (("$a" ::= V "s" + 200 ;;
      ASSERT (V "s$b" <=? V "s" + 200 &&? V "s" + 200 + 4 <=? V "s$e") ;;
      "na" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "na" >=? 2147483648) ("na" ::= V "na" - 4294967296)) ;;
    ("$v" ::= V "na" + 1 ;;
     "$a" ::= V "s" + 200 ;;
     ASSERT (V "s$b" <=? V "s" + 200 &&? V "s" + 200 + 4 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 200 ;;
      ASSERT (V "s$b" <=? V "s" + 200 &&? V "s" + 200 + 4 <=? V "s$e") ;;
      "na" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "na" >=? 2147483648) ("na" ::= V "na" - 4294967296)) ;;
    WHEN (V "na" >? 30) ("fl" ::= 8) ;;
    "$v" ::= V "s" ;;
    "$a" ::= V "m" + 64 ;;
    ASSERT (V "m$b" <=? V "m" + 64 &&? V "m" + 64 + 8 <=? V "m$e") ;;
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
    SKIP) (
    ("$a" ::= V "s" + 168 ;;
     ASSERT (V "s$b" <=? V "s" + 168 &&? V "s" + 168 + 8 <=? V "s$e") ;;
     "m" ::= A "mem" (V "$a") ;;
     "m$b" ::= A "mbase" (V "$a") ;;
     "m$e" ::= A "mend" (V "$a")) ;;
    CALL "ring_del" [V "m" + 0, V "m$b", V "m$e"]) ;;
  ("u" ::= V "s" + 184 ;;
   "u$b" ::= V "s$b" ;;
   "u$e" ::= V "s$e") ;;
  CALL "ring_ins" [V "m" + 0, V "m$b", V "m$e", V "u" + 0, V "u$b", V "u$e"] ;;
  ("$v" ::= BV.bor 32 (V "fl") 4 ;;
   "$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (("$a" ::= V "s" + 144 ;;
    ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
    "mtu" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "mtu" >=? 2147483648) ("mtu" ::= V "mtu" - 4294967296)) ;;
  ("$v" ::= BV.sub 64 (BV.add 64 160 (BV.cast 64 (V "mtu"))) 96 ;;
   "$a" ::= V "m" + 36 ;;
   ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("d" ::= V "m" + 96 ;;
   "d$b" ::= V "m$b" ;;
   "d$e" ::= V "m$e") ;;
  ("$v" ::= V "d" ;;
   "$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
   "mend"⟦V "$a"⟧ ::= V "d$e" ;;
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
   "$a" ::= V "m" + 56 ;;
   ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  ("$v" ::= V "z" ;;
   "$a" ::= V "m" + 16 ;;
   ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 8 <=? V "m$e") ;;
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
  ("$v" ::= V "z" ;;
   "$a" ::= V "m" + 24 ;;
   ASSERT (V "m$b" <=? V "m" + 24 &&? V "m" + 24 + 8 <=? V "m$e") ;;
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
  ("$v" ::= 0 ;;
   "$a" ::= V "m" + 72 ;;
   ASSERT (V "m$b" <=? V "m" + 72 &&? V "m" + 72 + 1 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 18446744073709551615 ;;
   "$a" ::= V "m" + 80 ;;
   ASSERT (V "m$b" <=? V "m" + 80 &&? V "m" + 80 + 8 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_pb_get" ::= V "m" + 0 ;;
   G "ret_pb_get$b" ::= V "m$b" ;;
   G "ret_pb_get$e" ::= V "m$e") ;;
  RET

def g_allocBody : Cmd :=
  WHEN (V "sz" ==? 0) (
    (G "ret_g_alloc" ::= 0 ;;
     G "ret_g_alloc$b" ::= 0 ;;
     G "ret_g_alloc$e" ::= 0) ;;
    RET) ;;
  CALL "malloc" [V "sz"] ;;
  ("r" ::= G "ret_malloc" + 0 ;;
   "r$b" ::= G "ret_malloc$b" ;;
   "r$e" ::= G "ret_malloc$e") ;;
  WHEN (V "r" ==? 0) STOP ;;
  (G "ret_g_alloc" ::= V "r" + 0 ;;
   G "ret_g_alloc$b" ::= V "r$b" ;;
   G "ret_g_alloc$e" ::= V "r$e") ;;
  RET

def ring_delBody : Cmd :=
  ("$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "e" + 8 ;;
   ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
   "y" ::= A "mem" (V "$a") ;;
   "y$b" ::= A "mbase" (V "$a") ;;
   "y$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "y" ;;
   "$a" ::= V "x" + 8 ;;
   ASSERT (V "x$b" <=? V "x" + 8 &&? V "x" + 8 + 8 <=? V "x$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "y$b" ;;
   "mend"⟦V "$a"⟧ ::= V "y$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "e" + 8 ;;
   ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
   "y" ::= A "mem" (V "$a") ;;
   "y$b" ::= A "mbase" (V "$a") ;;
   "y$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "y" ;;
   "$a" ::= V "x" + 0 ;;
   ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 8 <=? V "x$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "y$b" ;;
   "mend"⟦V "$a"⟧ ::= V "y$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  "$v" ::= V "z" ;;
  "$a" ::= V "e" + 8 ;;
  ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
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
  SKIP

def ring_insBody : Cmd :=
  ("$a" ::= V "h" + 0 ;;
   ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 8 <=? V "h$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "x$b" ;;
   "mend"⟦V "$a"⟧ ::= V "x$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "e" ;;
   "$a" ::= V "h" + 0 ;;
   ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 8 <=? V "h$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "e$b" ;;
   "mend"⟦V "$a"⟧ ::= V "e$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "h" ;;
   "$a" ::= V "e" + 8 ;;
   ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "h$b" ;;
   "mend"⟦V "$a"⟧ ::= V "h$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  "$v" ::= V "e" ;;
  "$a" ::= V "x" + 8 ;;
  ASSERT (V "x$b" <=? V "x" + 8 &&? V "x" + 8 + 8 <=? V "x$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "e$b" ;;
  "mend"⟦V "$a"⟧ ::= V "e$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def cfg6_inputBody : Cmd :=
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "data" ::= A "mem" (V "$a") ;;
   "data$b" ::= A "mbase" (V "$a") ;;
   "data$e" ::= A "mend" (V "$a")) ;;
  ("data" ::= V "data" + 8 ;;
   "data$b" ::= V "data$b" ;;
   "data$e" ::= V "data$e") ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "dl" >=? 2147483648) ("dl" ::= V "dl" - 4294967296)) ;;
  "dl" ::= BV.cast 32 (BV.sub 64 (V "dl") 8) ;;
  WHEN (V "dl" >=? 2147483648) ("dl" ::= V "dl" - 4294967296) ;;
  WHEN (V "dl" <? 4) RET ;;
  ("$a" ::= V "data" + 0 ;;
   ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "xid" ::= BV.band 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 255) 24) (BV.shl 32 (BV.band 32 (V "x") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "x") 16711680) 8) (BV.band 32 (BV.lshr 32 (V "x") 24) 255))) 16777215 ;;
  ("$a" ::= V "data" + 0 ;;
   ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 1 <=? V "data$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 11) (
    ("$a" ::= V "m" + 64 ;;
     ASSERT (V "m$b" <=? V "m" + 64 &&? V "m" + 64 + 8 <=? V "m$e") ;;
     "s" ::= A "mem" (V "$a") ;;
     "s$b" ::= A "mbase" (V "$a") ;;
     "s$e" ::= A "mend" (V "$a")) ;;
    ("od" ::= V "data" + 4 ;;
     "od$b" ::= V "data$b" ;;
     "od$e" ::= V "data$e") ;;
    CALL "cfg6_answer" [V "s" + 0, V "s$b", V "s$e", V "src" + 0, V "src$b", V "src$e", V "xid", V "od" + 0, V "od$b", V "od$e", V "dl" - 4])

def cfg6_answerBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "ri" ::= G "ret_alloca" + 0 ;;
    "ri$b" ::= G "ret_alloca$b" ;;
    "ri$e" ::= G "ret_alloca$e") ;;
   ("z" ::= 0 ;;
    "z$b" ::= 0 ;;
    "z$e" ::= 0) ;;
   ("$v" ::= V "z" ;;
    "$a" ::= V "ri" + 0 ;;
    ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 8 <=? V "ri$e") ;;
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
   ("$v" ::= 0 ;;
    "$a" ::= V "ri" + 8 ;;
    ASSERT (V "ri$b" <=? V "ri" + 8 &&? V "ri" + 8 + 4 <=? V "ri$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "ri" + 12 ;;
    ASSERT (V "ri$b" <=? V "ri" + 12 &&? V "ri" + 12 + 1 <=? V "ri$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "ri" + 13 ;;
    ASSERT (V "ri$b" <=? V "ri" + 13 &&? V "ri" + 13 + 1 <=? V "ri$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   (CALL "alloca" [28] ;;
    "s6" ::= G "ret_alloca" + 0 ;;
    "s6$b" ::= G "ret_alloca$b" ;;
    "s6$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [28] ;;
    "d6" ::= G "ret_alloca" + 0 ;;
    "d6$b" ::= G "ret_alloca$b" ;;
    "d6$e" ::= G "ret_alloca$e") ;;
   CALL "cfg6_scan" [V "s" + 0, V "s$b", V "s$e", V "od" + 0, V "od$b", V "od$e", V "ol", V "ri" + 0, V "ri$b", V "ri$e"] ;;
   WHEN (G "ret_cfg6_scan" <? 0) (
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "pb_get" [V "s" + 0, V "s$b", V "s$e"] ;;
   ("m" ::= G "ret_pb_get" + 0 ;;
    "m$b" ::= G "ret_pb_get$b" ;;
    "m$e" ::= G "ret_pb_get$e") ;;
   WHEN (V "m" ==? 0) (
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   (("$a" ::= V "m" + 36 ;;
     ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
   CALL "memset" [V "d" + 0, V "d$b", V "d$e", 0, V "l"] ;;
   ("$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("d" ::= V "d" + 16 ;;
    "d$b" ::= V "d$b" ;;
    "d$e" ::= V "d$e") ;;
   ("$v" ::= V "d" ;;
    "$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
    "mend"⟦V "$a"⟧ ::= V "d$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("w" ::= V "d" + 48 ;;
    "w$b" ::= V "d$b" ;;
    "w$e" ::= V "d$e") ;;
   (("$v" ::= 7 ;;
     "$a" ::= V "w" + 0 ;;
     ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "w" ::= V "w" + 1 ;;
    "w$b" ::= V "w$b" ;;
    "w$e" ::= V "w$e") ;;
   (("$v" ::= BV.band 32 (V "xid" / 65536) 255 ;;
     "$a" ::= V "w" + 0 ;;
     ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "w" ::= V "w" + 1 ;;
    "w$b" ::= V "w$b" ;;
    "w$e" ::= V "w$e") ;;
   (("$v" ::= BV.band 32 (V "xid" / 256) 255 ;;
     "$a" ::= V "w" + 0 ;;
     ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "w" ::= V "w" + 1 ;;
    "w$b" ::= V "w$b" ;;
    "w$e" ::= V "w$e") ;;
   (("$v" ::= BV.band 32 (V "xid") 255 ;;
     "$a" ::= V "w" + 0 ;;
     ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "w" ::= V "w" + 1 ;;
    "w$b" ::= V "w$b" ;;
    "w$e" ::= V "w$e") ;;
   ("$a" ::= V "ri" + 0 ;;
    ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 8 <=? V "ri$e") ;;
    "id" ::= A "mem" (V "$a") ;;
    "id$b" ::= A "mbase" (V "$a") ;;
    "id$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "id" !=? 0) (
     (("$a" ::= V "ri" + 8 ;;
       ASSERT (V "ri$b" <=? V "ri" + 8 &&? V "ri" + 8 + 4 <=? V "ri$e") ;;
       "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
     (("$v" ::= 0 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     (("$v" ::= 1 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     (("$v" ::= BV.band 32 (V "l" / 256) 255 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     (("$v" ::= BV.band 32 (V "l") 255 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     CALL "memcpy" [V "w" + 0, V "w$b", V "w$e", V "id" + 0, V "id$b", V "id$e", V "l"] ;;
     "w" ::= V "w" + V "l" ;;
     "w$b" ::= V "w$b" ;;
     "w$e" ::= V "w$e") ;;
   ("$a" ::= V "ri" + 12 ;;
    ASSERT (V "ri$b" <=? V "ri" + 12 &&? V "ri" + 12 + 1 <=? V "ri$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "x" !=? 0) (
     (("$v" ::= 0 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     (("$v" ::= 23 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     (("$v" ::= 0 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     (("$v" ::= 16 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     ("k" ::= V "s" + 76 ;;
      "k$b" ::= V "s$b" ;;
      "k$e" ::= V "s$e") ;;
     CALL "memcpy" [V "w" + 0, V "w$b", V "w$e", V "k" + 0, V "k$b", V "k$e", 16] ;;
     "w" ::= V "w" + 16 ;;
     "w$b" ::= V "w$b" ;;
     "w$e" ::= V "w$e") ;;
   ("$a" ::= V "ri" + 13 ;;
    ASSERT (V "ri$b" <=? V "ri" + 13 &&? V "ri" + 13 + 1 <=? V "ri$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "x" !=? 0) (
     ("sa" ::= V "s" + 48 ;;
      "sa$b" ::= V "s$b" ;;
      "sa$e" ::= V "s$e") ;;
     (("$v" ::= 0 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     (("$v" ::= 59 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     ("$a" ::= V "m" + 48 ;;
      ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     (("$a" ::= V "s" + 144 ;;
       ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
       "mtu" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "mtu" >=? 2147483648) ("mtu" ::= V "mtu" - 4294967296)) ;;
     "room" ::= V "d" + V "mtu" - (V "w" + 2) ;;
     ("$a" ::= V "s" + 416 ;;
      ASSERT (V "s$b" <=? V "s" + 416 &&? V "s" + 416 + 8 <=? V "s$e") ;;
      "fn" ::= A "mem" (V "$a") ;;
      "fn$b" ::= A "mbase" (V "$a") ;;
      "fn$e" ::= A "mend" (V "$a")) ;;
     ("k" ::= V "w" + 2 ;;
      "k$b" ::= V "w$b" ;;
      "k$e" ::= V "w$e") ;;
     CALL "fmt_bounded" [V "k" + 0, V "k$b", V "k$e", BV.cast 64 (V "room"), V "sa" + 0, V "sa$b", V "sa$e", V "fn" + 0, V "fn$b", V "fn$e"] ;;
     "ul" ::= BV.cast 32 (G "ret_fmt_bounded") ;;
     WHEN (V "ul" >=? 2147483648) ("ul" ::= V "ul" - 4294967296) ;;
     (("$v" ::= BV.band 32 (V "ul" / 256) 255 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     (("$v" ::= BV.band 32 (V "ul") 255 ;;
       "$a" ::= V "w" + 0 ;;
       ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= V "w" + 1 ;;
      "w$b" ::= V "w$b" ;;
      "w$e" ::= V "w$e") ;;
     "w" ::= V "w" + V "ul" ;;
     "w$b" ::= V "w$b" ;;
     "w$e" ::= V "w$e") ;;
   ("k" ::= V "s" + 48 ;;
    "k$b" ::= V "s$b" ;;
    "k$e" ::= V "s$e") ;;
   ("z" ::= V "s6" + 8 ;;
    "z$b" ::= V "s6$b" ;;
    "z$e" ::= V "s6$e") ;;
   CALL "memcpy" [V "z" + 0, V "z$b", V "z$e", V "k" + 0, V "k$b", V "k$e", 16] ;;
   ("$v" ::= 547 ;;
    "$a" ::= V "s6" + 2 ;;
    ASSERT (V "s6$b" <=? V "s6" + 2 &&? V "s6" + 2 + 2 <=? V "s6$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("k" ::= V "src" + 8 ;;
    "k$b" ::= V "src$b" ;;
    "k$e" ::= V "src$e") ;;
   ("z" ::= V "d6" + 8 ;;
    "z$b" ::= V "d6$b" ;;
    "z$e" ::= V "d6$e") ;;
   CALL "memcpy" [V "z" + 0, V "z$b", V "z$e", V "k" + 0, V "k$b", V "k$e", 16] ;;
   ("$a" ::= V "src" + 2 ;;
    ASSERT (V "src$b" <=? V "src" + 2 &&? V "src" + 2 + 2 <=? V "src$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "d6" + 2 ;;
    ASSERT (V "d6$b" <=? V "d6" + 2 &&? V "d6" + 2 + 2 <=? V "d6$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("d" ::= V "d" + 48 ;;
    "d$b" ::= V "d$b" ;;
    "d$e" ::= V "d$e") ;;
   ("$v" ::= V "d" ;;
    "$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
    "mend"⟦V "$a"⟧ ::= V "d$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("$v" ::= V "w" - V "d" ;;
    "$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "dgram6_out" [0, 0, 0, V "m" + 0, V "m$b", V "m$e", V "s6" + 0, V "s6$b", V "s6$e", V "d6" + 0, V "d6$b", V "d6$e"]) ;;
  G "stk_top" ::= V "$sp"

def cfg6_scanBody : Cmd :=
  WHILE (V "ol" >? 4) (
    ("$a" ::= V "od" + 0 ;;
     ASSERT (V "od$b" <=? V "od" + 0 &&? V "od" + 0 + 1 <=? V "od$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "od" + 1 ;;
     ASSERT (V "od$b" <=? V "od" + 1 &&? V "od" + 1 + 1 <=? V "od$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    "code" ::= V "x" * 256 + V "y" ;;
    ("$a" ::= V "od" + 2 ;;
     ASSERT (V "od$b" <=? V "od" + 2 &&? V "od" + 2 + 1 <=? V "od$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "od" + 3 ;;
     ASSERT (V "od$b" <=? V "od" + 3 &&? V "od" + 3 + 1 <=? V "od$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    "len" ::= V "x" * 256 + V "y" ;;
    WHEN (V "ol" <? V "len" + 4) (
      ("$a" ::= V "s" + 6008 ;;
       ASSERT (V "s$b" <=? V "s" + 6008 &&? V "s" + 6008 + 8 <=? V "s$e") ;;
       "cb" ::= A "mem" (V "$a") ;;
       "cb$b" ::= A "mbase" (V "$a") ;;
       "cb$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "cb" + 8 ;;
       ASSERT (V "cb$b" <=? V "cb" + 8 &&? V "cb" + 8 + 8 <=? V "cb$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$a" ::= V "s" + 6016 ;;
       ASSERT (V "s$b" <=? V "s" + 6016 &&? V "s" + 6016 + 8 <=? V "s$e") ;;
       "u" ::= A "mem" (V "$a") ;;
       "u$b" ::= A "mbase" (V "$a") ;;
       "u$e" ::= A "mend" (V "$a")) ;;
      CALL "on_bad_input" [0, 0, 0, V "u" + 0, V "u$b", V "u$e"] ;;
      G "ret_cfg6_scan" ::= -7 ;;
      RET) ;;
    IF (V "code" ==? 5) (
      G "ret_cfg6_scan" ::= -22 ;;
      RET) (
      IF (V "code" ==? 1) (
        WHEN (V "len" >? 256) (
          G "ret_cfg6_scan" ::= -7 ;;
          RET) ;;
        ("id" ::= V "od" + 4 ;;
         "id$b" ::= V "od$b" ;;
         "id$e" ::= V "od$e") ;;
        ("$v" ::= V "id" ;;
         "$a" ::= V "ri" + 0 ;;
         ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 8 <=? V "ri$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "id$b" ;;
         "mend"⟦V "$a"⟧ ::= V "id$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        "$v" ::= V "len" ;;
        "$a" ::= V "ri" + 8 ;;
        ASSERT (V "ri$b" <=? V "ri" + 8 &&? V "ri" + 8 + 4 <=? V "ri$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) (
        WHEN (V "code" ==? 6) (
          WHEN (V "len" % 2 !=? 0) (
            G "ret_cfg6_scan" ::= -22 ;;
            RET) ;;
          "i" ::= 0 ;;
          WHILE (V "i" <? V "len") (
            ("$a" ::= V "od" + (4 + V "i") ;;
             ASSERT (V "od$b" <=? V "od" + (4 + V "i") &&? V "od" + (4 + V "i") + 1 <=? V "od$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$a" ::= V "od" + (4 + V "i" + 1) ;;
             ASSERT (V "od$b" <=? V "od" + (4 + V "i" + 1) &&? V "od" + (4 + V "i" + 1) + 1 <=? V "od$e") ;;
             "y" ::= A "mem" (V "$a") + 256 * 0) ;;
            "rq" ::= V "x" * 256 + V "y" ;;
            IF (V "rq" ==? 23) (
              "$v" ::= 1 ;;
              "$a" ::= V "ri" + 12 ;;
              ASSERT (V "ri$b" <=? V "ri" + 12 &&? V "ri" + 12 + 1 <=? V "ri$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) (
              WHEN (V "rq" ==? 59) (
                "$v" ::= 1 ;;
                "$a" ::= V "ri" + 13 ;;
                ASSERT (V "ri$b" <=? V "ri" + 13 &&? V "ri" + 13 + 1 <=? V "ri$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP)) ;;
            "i" ::= V "i" + 2)))) ;;
    ("od" ::= V "od" + (V "len" + 4) ;;
     "od$b" ::= V "od$b" ;;
     "od$e" ::= V "od$e") ;;
    "ol" ::= V "ol" - (V "len" + 4)) ;;
  G "ret_cfg6_scan" ::= 0 ;;
  RET

def on_bad_inputBody : Cmd :=
  ("$a" ::= G "h_lg" + 40 ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 40 &&? G "h_lg" + 40 + 8 <=? G "h_lg$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "$v" ::= V "x" + 1 ;;
  "$a" ::= G "h_lg" + 40 ;;
  ASSERT (G "h_lg$b" <=? G "h_lg" + 40 &&? G "h_lg" + 40 + 8 <=? G "h_lg$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def fmt_boundedBody : Cmd :=
  "i" ::= 0 ;;
  ((WHEN (V "i" + 1 <? V "size") (
      "$v" ::= 116 ;;
      "$a" ::= V "buf" + V "i" ;;
      ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "i" ::= V "i" + 1) ;;
   (WHEN (V "i" + 1 <? V "size") (
      "$v" ::= 102 ;;
      "$a" ::= V "buf" + V "i" ;;
      ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "i" ::= V "i" + 1) ;;
   (WHEN (V "i" + 1 <? V "size") (
      "$v" ::= 116 ;;
      "$a" ::= V "buf" + V "i" ;;
      ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "i" ::= V "i" + 1) ;;
   (WHEN (V "i" + 1 <? V "size") (
      "$v" ::= 112 ;;
      "$a" ::= V "buf" + V "i" ;;
      ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "i" ::= V "i" + 1) ;;
   (WHEN (V "i" + 1 <? V "size") (
      "$v" ::= 58 ;;
      "$a" ::= V "buf" + V "i" ;;
      ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "i" ::= V "i" + 1) ;;
   (WHEN (V "i" + 1 <? V "size") (
      "$v" ::= 47 ;;
      "$a" ::= V "buf" + V "i" ;;
      ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "i" ::= V "i" + 1) ;;
   (WHEN (V "i" + 1 <? V "size") (
      "$v" ::= 47 ;;
      "$a" ::= V "buf" + V "i" ;;
      ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "i" ::= V "i" + 1) ;;
   (WHEN (V "i" + 1 <? V "size") (
      "$v" ::= 91 ;;
      "$a" ::= V "buf" + V "i" ;;
      ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "i" ::= V "i" + 1) ;;
   SKIP) ;;
  "j" ::= 0 ;;
  WHILE (V "j" <? 16) (
    WHEN (V "j" >? 0 &&? V "j" % 2 ==? 0) (
      WHEN (V "i" + 1 <? V "size") (
        "$v" ::= 58 ;;
        "$a" ::= V "buf" + V "i" ;;
        ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
      "i" ::= V "i" + 1) ;;
    ("$a" ::= V "sa" + V "j" ;;
     ASSERT (V "sa$b" <=? V "sa" + V "j" &&? V "sa" + V "j" + 1 <=? V "sa$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (IF (V "x" / 16 <? 10) ("c" ::= 48 + V "x" / 16) ("c" ::= 87 + V "x" / 16) ;;
     WHEN (V "i" + 1 <? V "size") (
       "$v" ::= V "c" ;;
       "$a" ::= V "buf" + V "i" ;;
       ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
     "i" ::= V "i" + 1) ;;
    (IF (V "x" % 16 <? 10) ("c" ::= 48 + V "x" % 16) ("c" ::= 87 + V "x" % 16) ;;
     WHEN (V "i" + 1 <? V "size") (
       "$v" ::= V "c" ;;
       "$a" ::= V "buf" + V "i" ;;
       ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
     "i" ::= V "i" + 1) ;;
    "j" ::= V "j" + 1) ;;
  (WHEN (V "i" + 1 <? V "size") (
     "$v" ::= 93 ;;
     "$a" ::= V "buf" + V "i" ;;
     ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
   "i" ::= V "i" + 1) ;;
  (WHEN (V "i" + 1 <? V "size") (
     "$v" ::= 47 ;;
     "$a" ::= V "buf" + V "i" ;;
     ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
   "i" ::= V "i" + 1) ;;
  "j" ::= 0 ;;
  ("$a" ::= V "name" + 0 ;;
   ASSERT (V "name$b" <=? V "name" + 0 &&? V "name" + 0 + 1 <=? V "name$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "x" !=? 0) (
    (WHEN (V "i" + 1 <? V "size") (
       "$v" ::= V "x" ;;
       "$a" ::= V "buf" + V "i" ;;
       ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
     "i" ::= V "i" + 1) ;;
    "j" ::= V "j" + 1 ;;
    "$a" ::= V "name" + V "j" ;;
    ASSERT (V "name$b" <=? V "name" + V "j" &&? V "name" + V "j" + 1 <=? V "name$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "size" >? 0) (
    IF (V "i" <? V "size") (
      "$v" ::= 0 ;;
      "$a" ::= V "buf" + V "i" ;;
      ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      "$v" ::= 0 ;;
      "$a" ::= V "buf" + (V "size" - 1) ;;
      ASSERT (V "buf$b" <=? V "buf" + (V "size" - 1) &&? V "buf" + (V "size" - 1) + 1 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP)) ;;
  IF (V "i" <? V "size") (
    G "ret_fmt_bounded" ::= V "i" ;;
    RET) (
    G "ret_fmt_bounded" ::= V "size" ;;
    RET)

def dgram6_outBody : Cmd :=
  ("$a" ::= G "h_lg" + 0 ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 0 &&? G "h_lg" + 0 + 8 <=? G "h_lg$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= V "x" + 1 ;;
   "$a" ::= G "h_lg" + 0 ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 0 &&? G "h_lg" + 0 + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= G "h_lg" + 8 ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 8 &&? G "h_lg" + 8 + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
  CALL "digest" [V "d" + 0, V "d$b", V "d$e", V "x"] ;;
  ("$v" ::= G "ret_digest" ;;
   "$a" ::= G "h_lg" + 16 ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 16 &&? G "h_lg" + 16 + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "sa" + 2 ;;
   ASSERT (V "sa$b" <=? V "sa" + 2 &&? V "sa" + 2 + 2 <=? V "sa$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= G "h_lg" + 24 ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 24 &&? G "h_lg" + 24 + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "da" + 2 ;;
   ASSERT (V "da$b" <=? V "da" + 2 &&? V "da" + 2 + 2 <=? V "da$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= G "h_lg" + 32 ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 32 &&? G "h_lg" + 32 + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"] ;;
  G "ret_dgram6_out" ::= 0 ;;
  RET

def digestBody : Cmd :=
  "h" ::= 7 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "p" + V "i" ;;
     ASSERT (V "p$b" <=? V "p" + V "i" &&? V "p" + V "i" + 1 <=? V "p$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "h" ::= BV.add 32 (BV.mul 32 (V "h") 31) (V "x") ;;
    "i" ::= V "i" + 1) ;;
  G "ret_digest" ::= V "h" ;;
  RET

def pb_putBody : Cmd :=
  WHEN (V "m" ==? 0) RET ;;
  ("$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (BV.band 32 (V "f") 4 !=? 0) (CALL "ring_del" [V "m" + 0, V "m$b", V "m$e"]) ;;
  ("$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (BV.band 32 (V "f") 1 !=? 0) (
    ("$a" ::= V "m" + 88 ;;
     ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
     "e" ::= A "mem" (V "$a") ;;
     "e$b" ::= A "mbase" (V "$a") ;;
     "e$e" ::= A "mend" (V "$a")) ;;
    CALL "free" [V "e" + 0, V "e$b", V "e$e"] ;;
    ("$a" ::= V "m" + 32 ;;
     ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= BV.band 32 (V "f") 4294967294 ;;
    "$a" ::= V "m" + 32 ;;
    ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  ("$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "f") 8 !=? 0) (
    ("$a" ::= V "m" + 64 ;;
     ASSERT (V "m$b" <=? V "m" + 64 &&? V "m" + 64 + 8 <=? V "m$e") ;;
     "c" ::= A "mem" (V "$a") ;;
     "c$b" ::= A "mbase" (V "$a") ;;
     "c$e" ::= A "mend" (V "$a")) ;;
    (("$a" ::= V "c" + 200 ;;
      ASSERT (V "c$b" <=? V "c" + 200 &&? V "c" + 200 + 4 <=? V "c$e") ;;
      "na" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "na" >=? 2147483648) ("na" ::= V "na" - 4294967296)) ;;
    ("$v" ::= V "na" - 1 ;;
     "$a" ::= V "c" + 200 ;;
     ASSERT (V "c$b" <=? V "c" + 200 &&? V "c" + 200 + 4 <=? V "c$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    CALL "free" [V "m" + 0, V "m$b", V "m$e"]) (
    ("$a" ::= V "m" + 32 ;;
     ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (BV.band 32 (V "f") 2 ==? 0) (
      ("$a" ::= V "m" + 64 ;;
       ASSERT (V "m$b" <=? V "m" + 64 &&? V "m" + 64 + 8 <=? V "m$e") ;;
       "c" ::= A "mem" (V "$a") ;;
       "c$b" ::= A "mbase" (V "$a") ;;
       "c$e" ::= A "mend" (V "$a")) ;;
      ("fq" ::= V "c" + 168 ;;
       "fq$b" ::= V "c$b" ;;
       "fq$e" ::= V "c$e") ;;
      CALL "ring_ins" [V "m" + 0, V "m$b", V "m$e", V "fq" + 0, V "fq$b", V "fq$e"] ;;
      "$v" ::= 2 ;;
      "$a" ::= V "m" + 32 ;;
      ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP))

/-- The configuration server of the 128-bit protocol (`cfg6_input` of
the library code). The harness gives the context host and resolver
addresses, one of two boot file names (bit 0 of `in[0]`) and a callback
table, puts the rest of the input (at most 1500 bytes: a datagram header and
the message) into a fresh packet buffer and passes it with a constant client
address and port. Its datagram output logs the count, the length, a digest
and both ports of the answer and releases it; its error callback counts. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_pb_get" : GVar), ("ret_pb_get$b" : GVar), ("ret_pb_get$e" : GVar), ("ret_g_alloc" : GVar), ("ret_g_alloc$b" : GVar), ("ret_g_alloc$e" : GVar), ("ret_ring_del" : GVar), ("ret_ring_ins" : GVar), ("ret_cfg6_input" : GVar), ("ret_cfg6_answer" : GVar), ("ret_cfg6_scan" : GVar), ("ret_on_bad_input" : GVar), ("ret_fmt_bounded" : GVar), ("ret_dgram6_out" : GVar), ("ret_digest" : GVar), ("ret_pb_put" : GVar), ("h_kind" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar)]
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
    (("main", proc [] [("a" : Var), ("k" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("cl" : Var), ("cl$b" : Var), ("cl$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] mainBody) : PName × Proc),
    (("pb_get", proc ["s", "s$b", "s$e"] [("fl" : Var), ("mtu" : Var), ("na" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("f" : Var), ("f$b" : Var), ("f$e" : Var), ("u" : Var), ("u$b" : Var), ("u$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("$a" : Var), ("$v" : Var)] pb_getBody) : PName × Proc),
    (("g_alloc", proc ["sz"] ["r", "r$b", "r$e", "$a", "$v"] g_allocBody) : PName × Proc),
    (("ring_del", proc ["e", "e$b", "e$e"] ["x", "x$b", "x$e", "y", "y$b", "y$e", "z", "z$b", "z$e", "$a", "$v"] ring_delBody) : PName × Proc),
    (("ring_ins", proc ["e", "e$b", "e$e", "h", "h$b", "h$e"] ["x", "x$b", "x$e", "$a", "$v"] ring_insBody) : PName × Proc),
    (("cfg6_input", proc ["src", "src$b", "src$e", "m", "m$b", "m$e"] ["dl", "x", "xid", "data", "data$b", "data$e", "s", "s$b", "s$e", "od", "od$b", "od$e", "$a", "$v"] cfg6_inputBody) : PName × Proc),
    (("cfg6_answer", proc ["s", "s$b", "s$e", "src", "src$b", "src$e", "xid", "od", "od$b", "od$e", "ol"] [("x" : Var), ("l" : Var), ("mtu" : Var), ("room" : Var), ("ul" : Var), ("ri" : Var), ("ri$b" : Var), ("ri$e" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("w" : Var), ("w$b" : Var), ("w$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("id" : Var), ("id$b" : Var), ("id$e" : Var), ("sa" : Var), ("sa$b" : Var), ("sa$e" : Var), ("s6" : Var), ("s6$b" : Var), ("s6$e" : Var), ("d6" : Var), ("d6$b" : Var), ("d6$e" : Var), ("k" : Var), ("k$b" : Var), ("k$e" : Var), ("fn" : Var), ("fn$b" : Var), ("fn$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] cfg6_answerBody) : PName × Proc),
    (("cfg6_scan", proc ["s", "s$b", "s$e", "od", "od$b", "od$e", "ol", "ri", "ri$b", "ri$e"] [("code" : Var), ("len" : Var), ("i" : Var), ("x" : Var), ("y" : Var), ("rq" : Var), ("cb" : Var), ("cb$b" : Var), ("cb$e" : Var), ("u" : Var), ("u$b" : Var), ("u$e" : Var), ("id" : Var), ("id$b" : Var), ("id$e" : Var), ("$a" : Var), ("$v" : Var)] cfg6_scanBody) : PName × Proc),
    (("on_bad_input", proc ["msg", "msg$b", "msg$e", "u", "u$b", "u$e"] ["x", "$a", "$v"] on_bad_inputBody) : PName × Proc),
    (("fmt_bounded", proc ["buf", "buf$b", "buf$e", "size", "sa", "sa$b", "sa$e", "name", "name$b", "name$e"] ["i", "j", "x", "c", "$a", "$v"] fmt_boundedBody) : PName × Proc),
    (("dgram6_out", proc ["so", "so$b", "so$e", "m", "m$b", "m$e", "sa", "sa$b", "sa$e", "da", "da$b", "da$e"] ["x", "d", "d$b", "d$e", "$a", "$v"] dgram6_outBody) : PName × Proc),
    (("digest", proc ["p", "p$b", "p$e", "k"] ["h", "i", "x", "$a", "$v"] digestBody) : PName × Proc),
    (("pb_put", proc ["m", "m$b", "m$e"] ["f", "na", "e", "e$b", "e$e", "c", "c$b", "c$e", "fq", "fq$b", "fq$e", "$a", "$v"] pb_putBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T8627
