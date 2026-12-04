/-
  memsafe benchmark `memsafe_7059`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7059Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7059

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
   (G "h_s" ::= V "s" + 0 ;;
    G "h_s$b" ::= V "s$b" ;;
    G "h_s$e" ::= V "s$e") ;;
   CALL "calloc" [64, 8] ;;
   (G "h_lg" ::= G "ret_calloc" + 0 ;;
    G "h_lg$b" ::= G "ret_calloc$b" ;;
    G "h_lg$e" ::= G "ret_calloc$e") ;;
   CALL "malloc" [6] ;;
   ("hw" ::= G "ret_malloc" + 0 ;;
    "hw$b" ::= G "ret_malloc$b" ;;
    "hw$e" ::= G "ret_malloc$e") ;;
   CALL "malloc" [6] ;;
   ("out" ::= G "ret_malloc" + 0 ;;
    "out$b" ::= G "ret_malloc$b" ;;
    "out$e" ::= G "ret_malloc$e") ;;
   (CALL "alloca" [16] ;;
    "ip" ::= G "ret_alloca" + 0 ;;
    "ip$b" ::= G "ret_alloca$b" ;;
    "ip$e" ::= G "ret_alloca$e") ;;
   "k" ::= 0 ;;
   "pos" ::= 0 ;;
   WHILE (V "pos" + 3 <=? G "$n" &&? V "k" <? 32) (
     ("$a" ::= G "$in" + V "pos" ;;
      ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= G "$in" + (V "pos" + 1) ;;
      ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1) &&? G "$in" + (V "pos" + 1) + 1 <=? G "$in$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= G "$in" + (V "pos" + 2) ;;
      ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 2) &&? G "$in" + (V "pos" + 2) + 1 <=? G "$in$e") ;;
      "e" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= 2 ;;
      "$a" ::= V "hw" + 0 ;;
      ASSERT (V "hw$b" <=? V "hw" + 0 &&? V "hw" + 0 + 1 <=? V "hw$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "hw" + 1 ;;
      ASSERT (V "hw$b" <=? V "hw" + 1 &&? V "hw" + 1 + 1 <=? V "hw$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "hw" + 2 ;;
      ASSERT (V "hw$b" <=? V "hw" + 2 &&? V "hw" + 2 + 1 <=? V "hw$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "hw" + 3 ;;
      ASSERT (V "hw$b" <=? V "hw" + 3 &&? V "hw" + 3 + 1 <=? V "hw$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "hw" + 4 ;;
      ASSERT (V "hw$b" <=? V "hw" + 4 &&? V "hw" + 4 + 1 <=? V "hw$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= V "e" ;;
      "$a" ::= V "hw" + 5 ;;
      ASSERT (V "hw$b" <=? V "hw" + 5 &&? V "hw" + 5 + 1 <=? V "hw$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     CALL "memset" [V "out" + 0, V "out$b", V "out$e", 0, 6] ;;
     CALL "memset" [V "ip" + 0, V "ip$b", V "ip$e", 0, 16] ;;
     IF (V "b" ==? 1) (
       ("$v" ::= 255 ;;
        "$a" ::= V "ip" + 0 ;;
        ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 2 ;;
        "$a" ::= V "ip" + 1 ;;
        ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 1 ;;
        "$a" ::= V "ip" + 11 ;;
        ASSERT (V "ip$b" <=? V "ip" + 11 &&? V "ip" + 11 + 1 <=? V "ip$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 255 ;;
        "$a" ::= V "ip" + 12 ;;
        ASSERT (V "ip$b" <=? V "ip" + 12 &&? V "ip" + 12 + 1 <=? V "ip$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "$v" ::= V "e" ;;
       "$a" ::= V "ip" + 15 ;;
       ASSERT (V "ip$b" <=? V "ip" + 15 &&? V "ip" + 15 + 1 <=? V "ip$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) (
       IF (V "b" ==? 2) (
         ("$v" ::= 254 ;;
          "$a" ::= V "ip" + 0 ;;
          ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= 128 ;;
          "$a" ::= V "ip" + 1 ;;
          ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "$v" ::= V "e" ;;
         "$a" ::= V "ip" + 15 ;;
         ASSERT (V "ip$b" <=? V "ip" + 15 &&? V "ip" + 15 + 1 <=? V "ip$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) (
         WHEN (V "b" !=? 0) (
           ("$v" ::= 254 ;;
            "$a" ::= V "ip" + 0 ;;
            ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           ("$v" ::= 192 ;;
            "$a" ::= V "ip" + 1 ;;
            ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "$v" ::= V "b" % 32 ;;
           "$a" ::= V "ip" + 15 ;;
           ASSERT (V "ip$b" <=? V "ip" + 15 &&? V "ip" + 15 + 1 <=? V "ip$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP))) ;;
     IF (V "c" % 2 ==? 1) (
       CALL "nb6_learn" [V "s" + 0, V "s$b", V "s$e", V "ip" + 0, V "ip$b", V "ip$e", V "hw" + 0, V "hw$b", V "hw$e"] ;;
       "$v" ::= -1 ;;
       "$a" ::= G "h_lg" + 16 * V "k" ;;
       ASSERT (G "h_lg$b" <=? G "h_lg" + 16 * V "k" &&? G "h_lg" + 16 * V "k" + 8 <=? G "h_lg$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) (
       CALL "nb6_lookup" [V "s" + 0, V "s$b", V "s$e", V "ip" + 0, V "ip$b", V "ip$e", V "out" + 0, V "out$b", V "out$e"] ;;
       "$v" ::= G "ret_nb6_lookup" ;;
       "$a" ::= G "h_lg" + 16 * V "k" ;;
       ASSERT (G "h_lg$b" <=? G "h_lg" + 16 * V "k" &&? G "h_lg" + 16 * V "k" + 8 <=? G "h_lg$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
     "x" ::= 0 ;;
     "i" ::= 0 ;;
     WHILE (V "i" <? 6) (
       ("$a" ::= V "out" + V "i" ;;
        ASSERT (V "out$b" <=? V "out" + V "i" &&? V "out" + V "i" + 1 <=? V "out$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * 0) ;;
       "x" ::= V "x" * 256 + V "t" ;;
       "i" ::= V "i" + 1) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= G "h_lg" + (16 * V "k" + 8) ;;
      ASSERT (G "h_lg$b" <=? G "h_lg" + (16 * V "k" + 8) &&? G "h_lg" + (16 * V "k" + 8) + 8 <=? G "h_lg$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     "pos" ::= V "pos" + 3 ;;
     "k" ::= V "k" + 1) ;;
   G "h_k" ::= V "k") ;;
  G "stk_top" ::= V "$sp"

def nb6_learnBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "ip" ::= G "ret_alloca" + 0 ;;
    "ip$b" ::= G "ret_alloca$b" ;;
    "ip$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "ip" + 0, V "ip$b", V "ip$e", V "ipv" + 0, V "ipv$b", V "ipv$e", 16] ;;
   (CALL "alloca" [46] ;;
    "as" ::= G "ret_alloca" + 0 ;;
    "as$b" ::= G "ret_alloca$b" ;;
    "as$e" ::= G "ret_alloca$e") ;;
   ("t" ::= V "s" + 5580 ;;
    "t$b" ::= V "s$b" ;;
    "t$e" ::= V "s$e") ;;
   (CALL "alloca" [18] ;;
    "es" ::= G "ret_alloca" + 0 ;;
    "es$b" ::= G "ret_alloca$b" ;;
    "es$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [16] ;;
    "z1" ::= G "ret_alloca" + 0 ;;
    "z1$b" ::= G "ret_alloca$b" ;;
    "z1$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [16] ;;
    "z2" ::= G "ret_alloca" + 0 ;;
    "z2$b" ::= G "ret_alloca$b" ;;
    "z2$e" ::= G "ret_alloca$e") ;;
   CALL "v6_to_text" [V "ip" + 0, V "ip$b", V "ip$e", V "as" + 0, V "as$b", V "as$e", 46] ;;
   ("$a" ::= V "ip" + 0 ;;
    ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "x" ==? 255) (
     G "stk_top" ::= V "$sp" ;;
     RET) (
     CALL "memset" [V "z1" + 0, V "z1$b", V "z1$e", 0, 16] ;;
     CALL "memcmp" [V "ip" + 0, V "ip$b", V "ip$e", V "z1" + 0, V "z1$b", V "z1$e", 16] ;;
     WHEN (G "ret_memcmp" ==? 0) (
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 16) (
     (("$a" ::= V "t" + 0 ;;
       "$v" ::= 384 ;;
       ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      "$a" ::= V "q" + 24 * V "i" ;;
      "$v" ::= 24 ;;
      ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("r" ::= V "q" + 8 ;;
      "r$b" ::= V "q$b" ;;
      "r$e" ::= V "q$e") ;;
     CALL "memcmp" [V "r" + 0, V "r$b", V "r$e", V "ip" + 0, V "ip$b", V "ip$e", 16] ;;
     WHEN (G "ret_memcmp" ==? 0) (
       (("$a" ::= V "t" + 0 ;;
         "$v" ::= 384 ;;
         ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        "$a" ::= V "q" + 24 * V "i" ;;
        "$v" ::= 24 ;;
        ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
        "q" ::= V "$a" ;;
        "q$b" ::= V "$a" ;;
        "q$e" ::= V "$a" + V "$v") ;;
       ("r" ::= V "q" + 0 ;;
        "r$b" ::= V "q$b" ;;
        "r$e" ::= V "q$e") ;;
       CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "hw" + 0, V "hw$b", V "hw$e", 6] ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "i" ::= V "i" + 1) ;;
   ("r" ::= V "t" + 384 ;;
    "r$b" ::= V "t$b" ;;
    "r$e" ::= V "t$e") ;;
   CALL "memset" [V "z2" + 0, V "z2$b", V "z2$e", 0, 16] ;;
   CALL "memcmp" [V "r" + 0, V "r$b", V "r$e", V "z2" + 0, V "z2$b", V "z2$e", 16] ;;
   WHEN (G "ret_memcmp" ==? 0) (
     ("r" ::= V "t" + 384 ;;
      "r$b" ::= V "t$b" ;;
      "r$e" ::= V "t$e") ;;
     CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "ip" + 0, V "ip$b", V "ip$e", 16]) ;;
   (("$a" ::= V "t" + 400 ;;
     ASSERT (V "t$b" <=? V "t" + 400 &&? V "t" + 400 + 4 <=? V "t$e") ;;
     "nv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "nv" >=? 2147483648) ("nv" ::= V "nv" - 4294967296)) ;;
   (("$a" ::= V "t" + 0 ;;
     "$v" ::= 384 ;;
     ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    "$a" ::= V "q" + 24 * V "nv" ;;
    "$v" ::= 24 ;;
    ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
    "q" ::= V "$a" ;;
    "q$b" ::= V "$a" ;;
    "q$e" ::= V "$a" + V "$v") ;;
   ("r" ::= V "q" + 8 ;;
    "r$b" ::= V "q$b" ;;
    "r$e" ::= V "q$e") ;;
   CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "ip" + 0, V "ip$b", V "ip$e", 16] ;;
   (("$a" ::= V "t" + 400 ;;
     ASSERT (V "t$b" <=? V "t" + 400 &&? V "t" + 400 + 4 <=? V "t$e") ;;
     "nv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "nv" >=? 2147483648) ("nv" ::= V "nv" - 4294967296)) ;;
   (("$a" ::= V "t" + 0 ;;
     "$v" ::= 384 ;;
     ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    "$a" ::= V "q" + 24 * V "nv" ;;
    "$v" ::= 24 ;;
    ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
    "q" ::= V "$a" ;;
    "q$b" ::= V "$a" ;;
    "q$e" ::= V "$a" + V "$v") ;;
   ("r" ::= V "q" + 0 ;;
    "r$b" ::= V "q$b" ;;
    "r$e" ::= V "q$e") ;;
   CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "hw" + 0, V "hw$b", V "hw$e", 6] ;;
   (("$a" ::= V "t" + 400 ;;
     ASSERT (V "t$b" <=? V "t" + 400 &&? V "t" + 400 + 4 <=? V "t$e") ;;
     "nv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "nv" >=? 2147483648) ("nv" ::= V "nv" - 4294967296)) ;;
   "$v" ::= (V "nv" + 1) % 16 ;;
   "$a" ::= V "t" + 400 ;;
   ASSERT (V "t$b" <=? V "t" + 400 &&? V "t" + 400 + 4 <=? V "t$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "stk_top" ::= V "$sp"

def v6_to_textBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [32] ;;
    "w" ::= G "ret_alloca" + 0 ;;
    "w$b" ::= G "ret_alloca$b" ;;
    "w$e" ::= G "ret_alloca$e") ;;
   CALL "memset" [V "w" + 0, V "w$b", V "w$e", 0, 32] ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 16) (
     ("$a" ::= V "src" + V "i" ;;
      ASSERT (V "src$b" <=? V "src" + V "i" &&? V "src" + V "i" + 1 <=? V "src$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "w" + 4 * (V "i" / 2) ;;
      ASSERT (V "w$b" <=? V "w" + 4 * (V "i" / 2) &&? V "w" + 4 * (V "i" / 2) + 4 <=? V "w$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     IF (V "i" % 2 ==? 0) (
       "$v" ::= BV.bor 32 (V "y") (V "x" * 256) ;;
       "$a" ::= V "w" + 4 * (V "i" / 2) ;;
       ASSERT (V "w$b" <=? V "w" + 4 * (V "i" / 2) &&? V "w" + 4 * (V "i" / 2) + 4 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) (
       "$v" ::= BV.bor 32 (V "y") (V "x") ;;
       "$a" ::= V "w" + 4 * (V "i" / 2) ;;
       ASSERT (V "w$b" <=? V "w" + 4 * (V "i" / 2) &&? V "w" + 4 * (V "i" / 2) + 4 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
     "i" ::= V "i" + 1) ;;
   "bb" ::= -1 ;;
   "bl" ::= 0 ;;
   "cb" ::= -1 ;;
   "cl" ::= 0 ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 8) (
     ("$a" ::= V "w" + 4 * V "i" ;;
      ASSERT (V "w$b" <=? V "w" + 4 * V "i" &&? V "w" + 4 * V "i" + 4 <=? V "w$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     IF (V "y" ==? 0) (
       IF (V "cb" ==? -1) (
         "cb" ::= V "i" ;;
         "cl" ::= 1) (
         "cl" ::= V "cl" + 1)) (
       WHEN (V "cb" !=? -1) (
         WHEN (V "bb" ==? -1 ||? V "bl" <? V "cl") (
           "bb" ::= V "cb" ;;
           "bl" ::= V "cl") ;;
         "cb" ::= -1)) ;;
     "i" ::= V "i" + 1) ;;
   WHEN (V "cb" !=? -1) (
     WHEN (V "bb" ==? -1 ||? V "bl" <? V "cl") (
       "bb" ::= V "cb" ;;
       "bl" ::= V "cl")) ;;
   WHEN (V "bb" !=? -1 &&? V "bl" <? 2) ("bb" ::= -1) ;;
   ("tp" ::= V "dst" + 0 ;;
    "tp$b" ::= V "dst$b" ;;
    "tp$e" ::= V "dst$e") ;;
   "i" ::= 0 ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1 &&? V "i" <? 8) (
     IF (V "bb" !=? -1 &&? V "bb" <=? V "i" &&? V "i" <? V "bb" + V "bl") (
       WHEN (V "i" ==? V "bb") (
         ("$v" ::= 58 ;;
          "$a" ::= V "tp" + 0 ;;
          ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 1 <=? V "tp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "tp" ::= V "tp" + 1 ;;
         "tp$b" ::= V "tp$b" ;;
         "tp$e" ::= V "tp$e")) (
       WHEN (V "i" !=? 0) (
         ("$v" ::= 58 ;;
          "$a" ::= V "tp" + 0 ;;
          ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 1 <=? V "tp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "tp" ::= V "tp" + 1 ;;
         "tp$b" ::= V "tp$b" ;;
         "tp$e" ::= V "tp$e") ;;
       ("$a" ::= V "w" + 20 ;;
        ASSERT (V "w$b" <=? V "w" + 20 &&? V "w" + 20 + 4 <=? V "w$e") ;;
        "wz5" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       IF (V "i" ==? 6 &&? V "bb" ==? 0 &&? (V "bl" ==? 6 ||? V "bl" ==? 5 &&? V "wz5" ==? 65535)) (
         "x" ::= 12 ;;
         WHILE (V "x" <? 16) (
           WHEN (V "x" >? 12) (
             ("$v" ::= 46 ;;
              "$a" ::= V "tp" + 0 ;;
              ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 1 <=? V "tp$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             "tp" ::= V "tp" + 1 ;;
             "tp$b" ::= V "tp$b" ;;
             "tp$e" ::= V "tp$e") ;;
           ("$a" ::= V "src" + V "x" ;;
            ASSERT (V "src$b" <=? V "src" + V "x" &&? V "src" + V "x" + 1 <=? V "src$e") ;;
            "y" ::= A "mem" (V "$a") + 256 * 0) ;;
           CALL "dec_digits" [V "tp" + 0, V "tp$b", V "tp$e", V "y"] ;;
           ("tp" ::= V "tp" + G "ret_dec_digits" ;;
            "tp$b" ::= V "tp$b" ;;
            "tp$e" ::= V "tp$e") ;;
           "x" ::= V "x" + 1) ;;
         "go" ::= 0) (
         ("$a" ::= V "w" + 4 * V "i" ;;
          ASSERT (V "w$b" <=? V "w" + 4 * V "i" &&? V "w" + 4 * V "i" + 4 <=? V "w$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         CALL "hex_digits" [V "tp" + 0, V "tp$b", V "tp$e", V "y"] ;;
         "tp" ::= V "tp" + G "ret_hex_digits" ;;
         "tp$b" ::= V "tp$b" ;;
         "tp$e" ::= V "tp$e")) ;;
     WHEN (V "go" ==? 1) ("i" ::= V "i" + 1)) ;;
   WHEN (V "bb" !=? -1 &&? V "bb" + V "bl" ==? 8) (
     ("$v" ::= 58 ;;
      "$a" ::= V "tp" + 0 ;;
      ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 1 <=? V "tp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "tp" ::= V "tp" + 1 ;;
     "tp$b" ::= V "tp$b" ;;
     "tp$e" ::= V "tp$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "tp" + 0 ;;
    ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 1 <=? V "tp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("tp" ::= V "tp" + 1 ;;
    "tp$b" ::= V "tp$b" ;;
    "tp$e" ::= V "tp$e") ;;
   WHEN (V "size" <? V "tp" - V "dst") (
     (G "ret_v6_to_text" ::= 0 ;;
      G "ret_v6_to_text$b" ::= 0 ;;
      G "ret_v6_to_text$e" ::= 0) ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (G "ret_v6_to_text" ::= V "dst" + 0 ;;
    G "ret_v6_to_text$b" ::= V "dst$b" ;;
    G "ret_v6_to_text$e" ::= V "dst$e") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def dec_digitsBody : Cmd :=
  "k" ::= 1 ;;
  "d" ::= 10 ;;
  WHILE (V "d" <=? V "v") (
    "k" ::= V "k" + 1 ;;
    "d" ::= V "d" * 10) ;;
  "d" ::= V "d" / 10 ;;
  WHILE (V "d" >? 0) (
    ("$v" ::= 48 + V "v" / V "d" % 10 ;;
     "$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("p" ::= V "p" + 1 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "d" ::= V "d" / 10) ;;
  G "ret_dec_digits" ::= V "k" ;;
  RET

def hex_digitsBody : Cmd :=
  "k" ::= 1 ;;
  "d" ::= 16 ;;
  WHILE (V "d" <=? V "v") (
    "k" ::= V "k" + 1 ;;
    "d" ::= V "d" * 16) ;;
  "d" ::= V "d" / 16 ;;
  "x" ::= 0 ;;
  WHILE (V "d" >? 0) (
    "x" ::= V "v" / V "d" % 16 ;;
    IF (V "x" <? 10) (
      "$v" ::= 48 + V "x" ;;
      "$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      "$v" ::= 87 + V "x" ;;
      "$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    ("p" ::= V "p" + 1 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "d" ::= V "d" / 16) ;;
  G "ret_hex_digits" ::= V "k" ;;
  RET

def nb6_lookupBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "ip" ::= G "ret_alloca" + 0 ;;
    "ip$b" ::= G "ret_alloca$b" ;;
    "ip$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "ip" + 0, V "ip$b", V "ip$e", V "ipv" + 0, V "ipv$b", V "ipv$e", 16] ;;
   (CALL "alloca" [46] ;;
    "as" ::= G "ret_alloca" + 0 ;;
    "as$b" ::= G "ret_alloca$b" ;;
    "as$e" ::= G "ret_alloca$e") ;;
   ("t" ::= V "s" + 5580 ;;
    "t$b" ::= V "s$b" ;;
    "t$e" ::= V "s$e") ;;
   (CALL "alloca" [18] ;;
    "es" ::= G "ret_alloca" + 0 ;;
    "es$b" ::= G "ret_alloca$b" ;;
    "es$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [16] ;;
    "z1" ::= G "ret_alloca" + 0 ;;
    "z1$b" ::= G "ret_alloca$b" ;;
    "z1$e" ::= G "ret_alloca$e") ;;
   CALL "v6_to_text" [V "ip" + 0, V "ip$b", V "ip$e", V "as" + 0, V "as$b", V "as$e", 46] ;;
   CALL "memset" [V "z1" + 0, V "z1$b", V "z1$e", 0, 16] ;;
   CALL "memcmp" [V "ip" + 0, V "ip$b", V "ip$e", V "z1" + 0, V "z1$b", V "z1$e", 16] ;;
   WHEN (G "ret_memcmp" ==? 0) (
     CALL "memset" [V "out" + 0, V "out$b", V "out$e", 255, 6] ;;
     G "ret_nb6_lookup" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "ip" + 0 ;;
    ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "x" ==? 255) (
     ("$v" ::= 51 ;;
      "$a" ::= V "out" + 0 ;;
      ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 51 ;;
      "$a" ::= V "out" + 1 ;;
      ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$a" ::= V "ip" + 12 ;;
      ASSERT (V "ip$b" <=? V "ip" + 12 &&? V "ip" + 12 + 1 <=? V "ip$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "out" + 2 ;;
      ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$a" ::= V "ip" + 13 ;;
      ASSERT (V "ip$b" <=? V "ip" + 13 &&? V "ip" + 13 + 1 <=? V "ip$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "out" + 3 ;;
      ASSERT (V "out$b" <=? V "out" + 3 &&? V "out" + 3 + 1 <=? V "out$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$a" ::= V "ip" + 14 ;;
      ASSERT (V "ip$b" <=? V "ip" + 14 &&? V "ip" + 14 + 1 <=? V "ip$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "out" + 4 ;;
      ASSERT (V "out$b" <=? V "out" + 4 &&? V "out" + 4 + 1 <=? V "out$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$a" ::= V "ip" + 15 ;;
      ASSERT (V "ip$b" <=? V "ip" + 15 &&? V "ip" + 15 + 1 <=? V "ip$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "out" + 5 ;;
      ASSERT (V "out$b" <=? V "out" + 5 &&? V "out" + 5 + 1 <=? V "out$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     G "ret_nb6_lookup" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 16) (
     (("$a" ::= V "t" + 0 ;;
       "$v" ::= 384 ;;
       ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      "$a" ::= V "q" + 24 * V "i" ;;
      "$v" ::= 24 ;;
      ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("r" ::= V "q" + 8 ;;
      "r$b" ::= V "q$b" ;;
      "r$e" ::= V "q$e") ;;
     CALL "memcmp" [V "r" + 0, V "r$b", V "r$e", V "ip" + 0, V "ip$b", V "ip$e", 16] ;;
     WHEN (G "ret_memcmp" ==? 0) (
       (("$a" ::= V "t" + 0 ;;
         "$v" ::= 384 ;;
         ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        "$a" ::= V "q" + 24 * V "i" ;;
        "$v" ::= 24 ;;
        ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
        "q" ::= V "$a" ;;
        "q$b" ::= V "$a" ;;
        "q$e" ::= V "$a" + V "$v") ;;
       ("r" ::= V "q" + 0 ;;
        "r$b" ::= V "q$b" ;;
        "r$e" ::= V "q$e") ;;
       CALL "memcpy" [V "out" + 0, V "out$b", V "out$e", V "r" + 0, V "r$b", V "r$e", 6] ;;
       G "ret_nb6_lookup" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "i" ::= V "i" + 1) ;;
   G "ret_nb6_lookup" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- The 128-bit neighbour cache (`nb6_learn`, `nb6_lookup` of
the library code) of a fresh context. The harness reads commands of
three bytes: an odd first byte learns, an even one looks up (into a 6-byte
buffer), the address (built in a 16-byte stack object, passed by value)
chosen by the second byte among the unspecified address, a multicast and a
link-local one ending with the third byte, and 32 site addresses; the
hardware address ends with the third byte. The log `h_lg` holds per command
the result and the six bytes looked up. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_nb6_learn" : GVar), ("ret_v6_to_text" : GVar), ("ret_v6_to_text$b" : GVar), ("ret_v6_to_text$e" : GVar), ("ret_dec_digits" : GVar), ("ret_hex_digits" : GVar), ("ret_nb6_lookup" : GVar), ("h_k" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar)]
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
    (("main", proc [] [("k" : Var), ("pos" : Var), ("c" : Var), ("b" : Var), ("e" : Var), ("x" : Var), ("t" : Var), ("i" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("hw" : Var), ("hw$b" : Var), ("hw$e" : Var), ("out" : Var), ("out$b" : Var), ("out$e" : Var), ("ip" : Var), ("ip$b" : Var), ("ip$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] mainBody) : PName × Proc),
    (("nb6_learn", proc ["s", "s$b", "s$e", "ipv", "ipv$b", "ipv$e", "hw", "hw$b", "hw$e"] [("i" : Var), ("x" : Var), ("nv" : Var), ("ip" : Var), ("ip$b" : Var), ("ip$e" : Var), ("as" : Var), ("as$b" : Var), ("as$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("es" : Var), ("es$b" : Var), ("es$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("z1" : Var), ("z1$b" : Var), ("z1$e" : Var), ("z2" : Var), ("z2$b" : Var), ("z2$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] nb6_learnBody) : PName × Proc),
    (("v6_to_text", proc ["src", "src$b", "src$e", "dst", "dst$b", "dst$e", "size"] [("i" : Var), ("x" : Var), ("y" : Var), ("bb" : Var), ("bl" : Var), ("cb" : Var), ("cl" : Var), ("len" : Var), ("go" : Var), ("wz5" : Var), ("tp" : Var), ("tp$b" : Var), ("tp$e" : Var), ("w" : Var), ("w$b" : Var), ("w$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] v6_to_textBody) : PName × Proc),
    (("dec_digits", proc ["p", "p$b", "p$e", "v"] ["k", "d", "$a", "$v"] dec_digitsBody) : PName × Proc),
    (("hex_digits", proc ["p", "p$b", "p$e", "v"] ["k", "d", "x", "$a", "$v"] hex_digitsBody) : PName × Proc),
    (("nb6_lookup", proc ["s", "s$b", "s$e", "ipv", "ipv$b", "ipv$e", "out", "out$b", "out$e"] [("i" : Var), ("x" : Var), ("ip" : Var), ("ip$b" : Var), ("ip$e" : Var), ("as" : Var), ("as$b" : Var), ("as$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("es" : Var), ("es$b" : Var), ("es$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("z1" : Var), ("z1$b" : Var), ("z1$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] nb6_lookupBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T7059
