/-
  memsafe benchmark `memsafe_8343`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8343Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8343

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
  IF (G "$n" <? 4) (
    G "h_kind" ::= 0) (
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
    ("$a" ::= G "$in" + 2 ;;
     ASSERT (G "$in$b" <=? G "$in" + 2 &&? G "$in" + 2 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= 576 + 4 * V "x" ;;
     "$a" ::= V "s" + 144 ;;
     ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$a" ::= G "$in" + 3 ;;
     ASSERT (G "$in$b" <=? G "$in" + 3 &&? G "$in" + 3 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= 576 + 4 * V "x" ;;
     "$a" ::= V "s" + 148 ;;
     ASSERT (V "s$b" <=? V "s" + 148 &&? V "s" + 148 + 4 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    CALL "calloc" [4, 8] ;;
    (G "h_lg" ::= G "ret_calloc" + 0 ;;
     G "h_lg$b" ::= G "ret_calloc$b" ;;
     G "h_lg$e" ::= G "ret_calloc$e") ;;
    CALL "calloc" [1, 424] ;;
    ("so" ::= G "ret_calloc" + 0 ;;
     "so$b" ::= G "ret_calloc$b" ;;
     "so$e" ::= G "ret_calloc$e") ;;
    ("$v" ::= V "s" ;;
     "$a" ::= V "so" + 40 ;;
     ASSERT (V "so$b" <=? V "so" + 40 &&? V "so" + 40 + 8 <=? V "so$e") ;;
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
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" % 2 ==? 1) (
      "$v" ::= 10 ;;
      "$a" ::= V "so" + 72 ;;
      ASSERT (V "so$b" <=? V "so" + 72 &&? V "so" + 72 + 2 <=? V "so$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) (
      "$v" ::= 2 ;;
      "$a" ::= V "so" + 72 ;;
      ASSERT (V "so$b" <=? V "so" + 72 &&? V "so" + 72 + 2 <=? V "so$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
    CALL "calloc" [1, 224] ;;
    ("tp" ::= G "ret_calloc" + 0 ;;
     "tp$b" ::= G "ret_calloc$b" ;;
     "tp$e" ::= G "ret_calloc$e") ;;
    ("$v" ::= V "so" ;;
     "$a" ::= V "tp" + 112 ;;
     ASSERT (V "tp$b" <=? V "tp" + 112 &&? V "tp" + 112 + 8 <=? V "tp$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "so$b" ;;
     "mend"⟦V "$a"⟧ ::= V "so$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= 16 * V "x" ;;
     "$a" ::= V "tp" + 32 ;;
     ASSERT (V "tp$b" <=? V "tp" + 32 &&? V "tp" + 32 + 2 <=? V "tp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    CALL "calloc" [1, 68] ;;
    ("ti" ::= G "ret_calloc" + 0 ;;
     "ti$b" ::= G "ret_calloc$b" ;;
     "ti$e" ::= G "ret_calloc$e") ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" / 2 % 2 ==? 1) (
      "$v" ::= 2 ;;
      "$a" ::= V "ti" + 61 ;;
      ASSERT (V "ti$b" <=? V "ti" + 61 &&? V "ti" + 61 + 1 <=? V "ti$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      "$v" ::= 0 ;;
      "$a" ::= V "ti" + 61 ;;
      ASSERT (V "ti$b" <=? V "ti" + 61 &&? V "ti" + 61 + 1 <=? V "ti$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    CALL "calloc" [1, G "$n" - 4 + 40] ;;
    ("op" ::= G "ret_calloc" + 0 ;;
     "op$b" ::= G "ret_calloc$b" ;;
     "op$e" ::= G "ret_calloc$e") ;;
    ("y" ::= G "$in" + 4 ;;
     "y$b" ::= G "$in$b" ;;
     "y$e" ::= G "$in$e") ;;
    CALL "memcpy" [V "op" + 0, V "op$b", V "op$e", V "y" + 0, V "y$b", V "y$e", G "$n" - 4] ;;
    CALL "seg_options" [V "tp" + 0, V "tp$b", V "tp$e", V "op" + 0, V "op$b", V "op$e", G "$n" - 4, V "ti" + 0, V "ti$b", V "ti$e"] ;;
    ("$a" ::= V "tp" + 32 ;;
     ASSERT (V "tp$b" <=? V "tp" + 32 &&? V "tp" + 32 + 2 <=? V "tp$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= V "x" ;;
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
    ("$a" ::= V "tp" + 172 ;;
     ASSERT (V "tp$b" <=? V "tp" + 172 &&? V "tp" + 172 + 4 <=? V "tp$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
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
    ("$a" ::= V "so" + (392 + 4) ;;
     ASSERT (V "so$b" <=? V "so" + (392 + 4) &&? V "so" + (392 + 4) + 4 <=? V "so$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$v" ::= V "x" ;;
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
    ("$a" ::= V "so" + (360 + 4) ;;
     ASSERT (V "so$b" <=? V "so" + (360 + 4) &&? V "so" + (360 + 4) + 4 <=? V "so$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= V "x" ;;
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
    SKIP)

def seg_optionsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [2] ;;
    "pm" ::= G "ret_alloca" + 0 ;;
    "pm$b" ::= G "ret_alloca$b" ;;
    "pm$e" ::= G "ret_alloca$e") ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1 &&? V "cnt" >? 0) (
     ("$a" ::= V "cp" + 0 ;;
      ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
      "opt" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "opt" ==? 0) (
       "go" ::= 0) (
       IF (V "opt" ==? 1) (
         "ol" ::= 1) (
         ("$a" ::= V "cp" + 1 ;;
          ASSERT (V "cp$b" <=? V "cp" + 1 &&? V "cp" + 1 + 1 <=? V "cp$e") ;;
          "ol" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "ol" <=? 0) ("go" ::= 0)) ;;
       WHEN (V "go" ==? 1) (
         WHEN (V "opt" ==? 2 &&? V "ol" ==? 4) (
           ("$a" ::= V "ti" + 61 ;;
            ASSERT (V "ti$b" <=? V "ti" + 61 &&? V "ti" + 61 + 1 <=? V "ti$e") ;;
            "fl" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (BV.band 8 (V "fl") 2 !=? 0) (
             ("q" ::= V "cp" + 2 ;;
              "q$b" ::= V "cp$b" ;;
              "q$e" ::= V "cp$e") ;;
             CALL "memcpy" [V "pm" + 0, V "pm$b", V "pm$e", V "q" + 0, V "q$b", V "q$e", 2] ;;
             ("$a" ::= V "pm" + 0 ;;
              ASSERT (V "pm$b" <=? V "pm" + 0 &&? V "pm" + 0 + 2 <=? V "pm$e") ;;
              "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "m") 255) 8) (BV.lshr 16 (BV.band 16 (V "m") 65280) 8) ;;
              "$a" ::= V "pm" + 0 ;;
              ASSERT (V "pm$b" <=? V "pm" + 0 &&? V "pm" + 0 + 2 <=? V "pm$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              SKIP) ;;
             ("$a" ::= V "pm" + 0 ;;
              ASSERT (V "pm$b" <=? V "pm" + 0 &&? V "pm" + 0 + 2 <=? V "pm$e") ;;
              "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             CALL "seg_size" [V "tp" + 0, V "tp$b", V "tp$e", V "m"])) ;;
         "cnt" ::= V "cnt" - V "ol" ;;
         "cp" ::= V "cp" + V "ol" ;;
         "cp$b" ::= V "cp$b" ;;
         "cp$e" ::= V "cp$e")))) ;;
  G "stk_top" ::= V "$sp"

def seg_sizeBody : Cmd :=
  ("$a" ::= V "tp" + 112 ;;
   ASSERT (V "tp$b" <=? V "tp" + 112 &&? V "tp" + 112 + 8 <=? V "tp$e") ;;
   "so" ::= A "mem" (V "$a") ;;
   "so$b" ::= A "mbase" (V "$a") ;;
   "so$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "so" + 72 ;;
   ASSERT (V "so$b" <=? V "so" + 72 &&? V "so" + 72 + 2 <=? V "so$e") ;;
   "fam" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (V "fam" ==? 2) (
    (("$a" ::= V "so" + 40 ;;
      ASSERT (V "so$b" <=? V "so" + 40 &&? V "so" + 40 + 8 <=? V "so$e") ;;
      "c" ::= A "mem" (V "$a") ;;
      "c$b" ::= A "mbase" (V "$a") ;;
      "c$e" ::= A "mend" (V "$a")) ;;
     (("$a" ::= V "c" + 144 ;;
       ASSERT (V "c$b" <=? V "c" + 144 &&? V "c" + 144 + 4 <=? V "c$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "a" >=? 2147483648) ("a" ::= V "a" - 4294967296)) ;;
     ("$a" ::= V "so" + 40 ;;
      ASSERT (V "so$b" <=? V "so" + 40 &&? V "so" + 40 + 8 <=? V "so$e") ;;
      "c" ::= A "mem" (V "$a") ;;
      "c$b" ::= A "mbase" (V "$a") ;;
      "c$e" ::= A "mend" (V "$a")) ;;
     (("$a" ::= V "c" + 148 ;;
       ASSERT (V "c$b" <=? V "c" + 148 &&? V "c" + 148 + 4 <=? V "c$e") ;;
       "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "b" >=? 2147483648) ("b" ::= V "b" - 4294967296)) ;;
     IF (V "a" <? V "b") (
       ("$a" ::= V "so" + 40 ;;
        ASSERT (V "so$b" <=? V "so" + 40 &&? V "so" + 40 + 8 <=? V "so$e") ;;
        "c" ::= A "mem" (V "$a") ;;
        "c$b" ::= A "mbase" (V "$a") ;;
        "c$e" ::= A "mend" (V "$a")) ;;
       (("$a" ::= V "c" + 144 ;;
         ASSERT (V "c$b" <=? V "c" + 144 &&? V "c" + 144 + 4 <=? V "c$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "a" >=? 2147483648) ("a" ::= V "a" - 4294967296)) ;;
       "mss" ::= V "a") (
       ("$a" ::= V "so" + 40 ;;
        ASSERT (V "so$b" <=? V "so" + 40 &&? V "so" + 40 + 8 <=? V "so$e") ;;
        "c" ::= A "mem" (V "$a") ;;
        "c$b" ::= A "mbase" (V "$a") ;;
        "c$e" ::= A "mend" (V "$a")) ;;
       (("$a" ::= V "c" + 148 ;;
         ASSERT (V "c$b" <=? V "c" + 148 &&? V "c" + 148 + 4 <=? V "c$e") ;;
         "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "b" >=? 2147483648) ("b" ::= V "b" - 4294967296)) ;;
       "mss" ::= V "b")) ;;
    "mss" ::= BV.cast 32 (BV.sub 64 (BV.cast 64 (V "mss")) 40) ;;
    WHEN (V "mss" >=? 2147483648) ("mss" ::= V "mss" - 4294967296)) (
    IF (V "fam" ==? 10) (
      (("$a" ::= V "so" + 40 ;;
        ASSERT (V "so$b" <=? V "so" + 40 &&? V "so" + 40 + 8 <=? V "so$e") ;;
        "c" ::= A "mem" (V "$a") ;;
        "c$b" ::= A "mbase" (V "$a") ;;
        "c$e" ::= A "mend" (V "$a")) ;;
       (("$a" ::= V "c" + 144 ;;
         ASSERT (V "c$b" <=? V "c" + 144 &&? V "c" + 144 + 4 <=? V "c$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "a" >=? 2147483648) ("a" ::= V "a" - 4294967296)) ;;
       ("$a" ::= V "so" + 40 ;;
        ASSERT (V "so$b" <=? V "so" + 40 &&? V "so" + 40 + 8 <=? V "so$e") ;;
        "c" ::= A "mem" (V "$a") ;;
        "c$b" ::= A "mbase" (V "$a") ;;
        "c$e" ::= A "mend" (V "$a")) ;;
       (("$a" ::= V "c" + 148 ;;
         ASSERT (V "c$b" <=? V "c" + 148 &&? V "c" + 148 + 4 <=? V "c$e") ;;
         "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "b" >=? 2147483648) ("b" ::= V "b" - 4294967296)) ;;
       IF (V "a" <? V "b") (
         ("$a" ::= V "so" + 40 ;;
          ASSERT (V "so$b" <=? V "so" + 40 &&? V "so" + 40 + 8 <=? V "so$e") ;;
          "c" ::= A "mem" (V "$a") ;;
          "c$b" ::= A "mbase" (V "$a") ;;
          "c$e" ::= A "mend" (V "$a")) ;;
         (("$a" ::= V "c" + 144 ;;
           ASSERT (V "c$b" <=? V "c" + 144 &&? V "c" + 144 + 4 <=? V "c$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHEN (V "a" >=? 2147483648) ("a" ::= V "a" - 4294967296)) ;;
         "mss" ::= V "a") (
         ("$a" ::= V "so" + 40 ;;
          ASSERT (V "so$b" <=? V "so" + 40 &&? V "so" + 40 + 8 <=? V "so$e") ;;
          "c" ::= A "mem" (V "$a") ;;
          "c$b" ::= A "mbase" (V "$a") ;;
          "c$e" ::= A "mend" (V "$a")) ;;
         (("$a" ::= V "c" + 148 ;;
           ASSERT (V "c$b" <=? V "c" + 148 &&? V "c" + 148 + 4 <=? V "c$e") ;;
           "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHEN (V "b" >=? 2147483648) ("b" ::= V "b" - 4294967296)) ;;
         "mss" ::= V "b")) ;;
      "mss" ::= BV.cast 32 (BV.sub 64 (BV.cast 64 (V "mss")) 60) ;;
      WHEN (V "mss" >=? 2147483648) ("mss" ::= V "mss" - 4294967296)) (
      FAIL)) ;;
  WHEN (V "ofr" !=? 0) (WHEN (V "ofr" <=? BV.cast 32 (V "mss")) ("mss" ::= V "ofr")) ;;
  WHEN (V "mss" <? 32) ("mss" ::= 32) ;;
  ("$a" ::= V "tp" + 32 ;;
   ASSERT (V "tp$b" <=? V "tp" + 32 &&? V "tp" + 32 + 2 <=? V "tp$e") ;;
   "mx" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (V "mss" <? V "mx" ||? V "ofr" !=? 0) (
    IF (V "mss" <? 32768) (
      "$v" ::= V "mss" ;;
      "$a" ::= V "tp" + 32 ;;
      ASSERT (V "tp$b" <=? V "tp" + 32 &&? V "tp" + 32 + 2 <=? V "tp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) (
      "$v" ::= 32768 ;;
      "$a" ::= V "tp" + 32 ;;
      ASSERT (V "tp$b" <=? V "tp" + 32 &&? V "tp" + 32 + 2 <=? V "tp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP)) ;;
  ("$v" ::= V "mss" ;;
   "$a" ::= V "tp" + 172 ;;
   ASSERT (V "tp$b" <=? V "tp" + 172 &&? V "tp" + 172 + 4 <=? V "tp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  IF (131072 % V "mss" !=? 0) ("r1" ::= V "mss" - 131072 % V "mss") ("r1" ::= 0) ;;
  ("q" ::= V "so" + 392 ;;
   "q$b" ::= V "so$b" ;;
   "q$e" ::= V "so$e") ;;
  CALL "cb_reserve" [V "q" + 0, V "q$b", V "q$e", 131072 + V "r1"] ;;
  IF (131072 % V "mss" !=? 0) ("r2" ::= V "mss" - 131072 % V "mss") ("r2" ::= 0) ;;
  ("q" ::= V "so" + 360 ;;
   "q$b" ::= V "so$b" ;;
   "q$e" ::= V "so$e") ;;
  CALL "cb_reserve" [V "q" + 0, V "q$b", V "q$e", 131072 + V "r2"] ;;
  G "ret_seg_size" ::= V "mss" ;;
  RET

def cb_reserveBody : Cmd :=
  WHEN (V "size" >? 4294967295) FAIL ;;
  ("$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  CALL "g_resize" [V "d" + 0, V "d$b", V "d$e", V "size"] ;;
  ("p" ::= G "ret_g_resize" + 0 ;;
   "p$b" ::= G "ret_g_resize$b" ;;
   "p$e" ::= G "ret_g_resize$e") ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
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
   SKIP) ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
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
   SKIP) ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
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
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= BV.cast 32 (V "size") ;;
  "$a" ::= V "b" + 4 ;;
  ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def g_resizeBody : Cmd :=
  WHEN (V "sz" ==? 0) (
    CALL "free" [V "p" + 0, V "p$b", V "p$e"] ;;
    (G "ret_g_resize" ::= 0 ;;
     G "ret_g_resize$b" ::= 0 ;;
     G "ret_g_resize$e" ::= 0) ;;
    RET) ;;
  CALL "realloc" [V "p" + 0, V "p$b", V "p$e", V "sz"] ;;
  ("r" ::= G "ret_realloc" + 0 ;;
   "r$b" ::= G "ret_realloc$b" ;;
   "r$e" ::= G "ret_realloc$e") ;;
  WHEN (V "r" ==? 0) STOP ;;
  (G "ret_g_resize" ::= V "r" + 0 ;;
   G "ret_g_resize$b" ::= V "r$b" ;;
   G "ret_g_resize$e" ::= V "r$e") ;;
  RET

/-- The option list of a stream-protocol segment (`seg_options` of
the library code). The harness builds a zeroed socket (family from bit
0 of `in[0]`, its context's link sizes from `in[2]` and `in[3]`), a zeroed
connection record over it (largest segment `16 in[1]`) and a zeroed
segment header (SYN when bit 1 of `in[0]`), copies the options (the input
after four bytes) into a zeroed buffer 40 bytes longer, and walks them. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_seg_options" : GVar), ("ret_seg_size" : GVar), ("ret_cb_reserve" : GVar), ("ret_g_resize" : GVar), ("ret_g_resize$b" : GVar), ("ret_g_resize$e" : GVar), ("h_kind" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar)]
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
    (("main", proc [] [("x" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("so" : Var), ("so$b" : Var), ("so$e" : Var), ("tp" : Var), ("tp$b" : Var), ("tp$e" : Var), ("ti" : Var), ("ti$b" : Var), ("ti$e" : Var), ("op" : Var), ("op$b" : Var), ("op$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("$a" : Var), ("$v" : Var)] mainBody) : PName × Proc),
    (("seg_options", proc ["tp", "tp$b", "tp$e", "cp", "cp$b", "cp$e", "cnt", "ti", "ti$b", "ti$e"] ["opt", "ol", "go", "fl", "m", "pm", "pm$b", "pm$e", "q", "q$b", "q$e", "$a", "$v", "$sp"] seg_optionsBody) : PName × Proc),
    (("seg_size", proc ["tp", "tp$b", "tp$e", "ofr"] [("fam" : Var), ("a" : Var), ("b" : Var), ("mss" : Var), ("mx" : Var), ("r1" : Var), ("r2" : Var), ("so" : Var), ("so$b" : Var), ("so$e" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("$a" : Var), ("$v" : Var)] seg_sizeBody) : PName × Proc),
    (("cb_reserve", proc ["b", "b$b", "b$e", "size"] ["d", "d$b", "d$e", "p", "p$b", "p$e", "$a", "$v"] cb_reserveBody) : PName × Proc),
    (("g_resize", proc ["p", "p$b", "p$e", "sz"] ["r", "r$b", "r$e", "$a", "$v"] g_resizeBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `300000` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 300000 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T8343
