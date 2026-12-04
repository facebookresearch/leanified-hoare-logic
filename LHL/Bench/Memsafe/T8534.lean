/-
  memsafe benchmark `memsafe_8534`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8534Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8534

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
  G "h_kind" ::= 0 ;;
  WHEN (G "$n" >=? 22) (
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
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= 68 + 4 * (V "a" % 32) ;;
     "$a" ::= V "s" + 144 ;;
     ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    CALL "calloc" [35, 8] ;;
    (G "h_lg" ::= G "ret_calloc" + 0 ;;
     G "h_lg$b" ::= G "ret_calloc$b" ;;
     G "h_lg$e" ::= G "ret_calloc$e") ;;
    CALL "pb_get" [V "s" + 0, V "s$b", V "s$e"] ;;
    ("m" ::= G "ret_pb_get" + 0 ;;
     "m$b" ::= G "ret_pb_get$b" ;;
     "m$e" ::= G "ret_pb_get$e") ;;
    "k" ::= G "$n" - 2 ;;
    (("$a" ::= V "s" + 144 ;;
      ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
      "mtu" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "mtu" >=? 2147483648) ("mtu" ::= V "mtu" - 4294967296)) ;;
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "mtu" + 64 - V "b" % 16 <? V "k") ("k" ::= V "mtu" + 64 - V "b" % 16) ;;
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("d" ::= V "d" + V "b" % 16 ;;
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
    ("y" ::= G "$in" + 2 ;;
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
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("$v" ::= V "k" ;;
     "$a" ::= V "d" + 2 ;;
     ASSERT (V "d$b" <=? V "d" + 2 &&? V "d" + 2 + 2 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    CALL "net_output" [0, 0, 0, V "m" + 0, V "m$b", V "m$e"] ;;
    ("$v" ::= G "ret_net_output" ;;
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
    ("$a" ::= V "s" + 280 ;;
     ASSERT (V "s$b" <=? V "s" + 280 &&? V "s" + 280 + 2 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "$v" ::= V "x" ;;
    "$a" ::= G "h_lg" + 272 ;;
    ASSERT (G "h_lg$b" <=? G "h_lg" + 272 &&? G "h_lg" + 272 + 8 <=? G "h_lg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP)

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

def net_outputBody : Cmd :=
  ("$a" ::= V "m0" + 64 ;;
   ASSERT (V "m0$b" <=? V "m0" + 64 &&? V "m0" + 64 + 8 <=? V "m0$e") ;;
   "c" ::= A "mem" (V "$a") ;;
   "c$b" ::= A "mbase" (V "$a") ;;
   "c$e" ::= A "mend" (V "$a")) ;;
  ("m" ::= V "m0" + 0 ;;
   "m$b" ::= V "m0$b" ;;
   "m$e" ::= V "m0$e") ;;
  "hb" ::= 20 ;;
  "err" ::= 0 ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "ip" ::= A "mem" (V "$a") ;;
   "ip$b" ::= A "mbase" (V "$a") ;;
   "ip$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "ip" + 0 ;;
   ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.bor 8 (BV.band 8 (V "x") 15) 64 ;;
   "$a" ::= V "ip" + 0 ;;
   ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "ip" + 6 ;;
   ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= BV.band 16 (V "x") 16384 ;;
   "$a" ::= V "ip" + 6 ;;
   ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "c" + 280 ;;
   ASSERT (V "c$b" <=? V "c" + 280 &&? V "c" + 280 + 2 <=? V "c$e") ;;
   "id" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= BV.add 16 (V "id") 1 ;;
   "$a" ::= V "c" + 280 ;;
   ASSERT (V "c$b" <=? V "c" + 280 &&? V "c" + 280 + 2 <=? V "c$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "id") 255) 8) (BV.lshr 16 (BV.band 16 (V "id") 65280) 8) ;;
   "$a" ::= V "ip" + 4 ;;
   ASSERT (V "ip$b" <=? V "ip" + 4 &&? V "ip" + 4 + 2 <=? V "ip$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "ip" + 0 ;;
   ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.bor 8 (BV.band 8 (V "x") 240) (BV.band 8 (V "hb" / 4) 15) ;;
   "$a" ::= V "ip" + 0 ;;
   ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "ip" + 2 ;;
   ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
   "il" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  (("$a" ::= V "c" + 144 ;;
    ASSERT (V "c$b" <=? V "c" + 144 &&? V "c" + 144 + 4 <=? V "c$e") ;;
    "mtu" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "mtu" >=? 2147483648) ("mtu" ::= V "mtu" - 4294967296)) ;;
  IF (V "il" <=? V "mtu") (
    ("$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (BV.band 16 (V "x") 65280) 8) ;;
     "$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$a" ::= V "ip" + 6 ;;
     ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (BV.band 16 (V "x") 65280) 8) ;;
     "$a" ::= V "ip" + 6 ;;
     ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "ip" + 10 ;;
     ASSERT (V "ip$b" <=? V "ip" + 10 &&? V "ip" + 10 + 2 <=? V "ip$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    CALL "sum16" [V "m" + 0, V "m$b", V "m$e", V "hb"] ;;
    ("$v" ::= G "ret_sum16" ;;
     "$a" ::= V "ip" + 10 ;;
     ASSERT (V "ip$b" <=? V "ip" + 10 &&? V "ip" + 10 + 2 <=? V "ip$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    CALL "wire_out" [V "so" + 0, V "so$b", V "so$e", V "m" + 0, V "m$b", V "m$e"]) (
    ("$a" ::= V "ip" + 6 ;;
     ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 16 (V "x") 16384 !=? 0) (
      "err" ::= -1 ;;
      CALL "pb_put" [V "m0" + 0, V "m0$b", V "m0$e"]) (
      (("$a" ::= V "c" + 144 ;;
        ASSERT (V "c$b" <=? V "c" + 144 &&? V "c" + 144 + 4 <=? V "c$e") ;;
        "mtu" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "mtu" >=? 2147483648) ("mtu" ::= V "mtu" - 4294967296)) ;;
      "len" ::= BV.band 32 (BV.sub 32 (V "mtu") (V "hb")) 4294967288 ;;
      WHEN (V "len" >=? 2147483648) ("len" ::= V "len" - 4294967296) ;;
      IF (V "len" <? 8) (
        "err" ::= -1 ;;
        CALL "pb_put" [V "m0" + 0, V "m0$b", V "m0$e"]) (
        "fl0" ::= V "len" ;;
        ("nx" ::= V "m" + 16 ;;
         "nx$b" ::= V "m$b" ;;
         "nx$e" ::= V "m$e") ;;
        ("m0" ::= V "m" + 0 ;;
         "m0$b" ::= V "m$b" ;;
         "m0$e" ::= V "m$e") ;;
        "fhl" ::= 20 ;;
        "off" ::= V "hb" + V "len" ;;
        "go" ::= 1 ;;
        ("$a" ::= V "ip" + 2 ;;
         ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
         "il" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        WHILE (V "go" ==? 1 &&? V "off" <? V "il") (
          CALL "pb_get" [V "c" + 0, V "c$b", V "c$e"] ;;
          ("m" ::= G "ret_pb_get" + 0 ;;
           "m$b" ::= G "ret_pb_get$b" ;;
           "m$e" ::= G "ret_pb_get$e") ;;
          IF (V "m" ==? 0) (
            "err" ::= -1 ;;
            "go" ::= 0) (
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
             "fh" ::= A "mem" (V "$a") ;;
             "fh$b" ::= A "mbase" (V "$a") ;;
             "fh$e" ::= A "mend" (V "$a")) ;;
            CALL "memcpy" [V "fh" + 0, V "fh$b", V "fh$e", V "ip" + 0, V "ip$b", V "ip$e", 20] ;;
            ("$v" ::= V "fhl" ;;
             "$a" ::= V "m" + 56 ;;
             ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$a" ::= V "ip" + 6 ;;
             ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= BV.add 32 ((V "off" - V "hb") / 8) (BV.band 32 (V "x") 4294959103) ;;
             "$a" ::= V "fh" + 6 ;;
             ASSERT (V "fh$b" <=? V "fh" + 6 &&? V "fh" + 6 + 2 <=? V "fh$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             SKIP) ;;
            ("$a" ::= V "ip" + 6 ;;
             ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            WHEN (BV.band 16 (V "x") 8192 !=? 0) (
              ("$a" ::= V "fh" + 6 ;;
               ASSERT (V "fh$b" <=? V "fh" + 6 &&? V "fh" + 6 + 2 <=? V "fh$e") ;;
               "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              "$v" ::= BV.bor 16 (V "x") 8192 ;;
              "$a" ::= V "fh" + 6 ;;
              ASSERT (V "fh$b" <=? V "fh" + 6 &&? V "fh" + 6 + 2 <=? V "fh$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              SKIP) ;;
            ("$a" ::= V "ip" + 2 ;;
             ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
             "il" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            IF (V "il" <=? V "off" + V "len") (
              "len" ::= V "il" - V "off") (
              ("$a" ::= V "fh" + 6 ;;
               ASSERT (V "fh$b" <=? V "fh" + 6 &&? V "fh" + 6 + 2 <=? V "fh$e") ;;
               "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              "$v" ::= BV.bor 16 (V "x") 8192 ;;
              "$a" ::= V "fh" + 6 ;;
              ASSERT (V "fh$b" <=? V "fh" + 6 &&? V "fh" + 6 + 2 <=? V "fh$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              SKIP) ;;
            ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "len" + V "fhl") 255) 8) (BV.lshr 16 (BV.band 16 (V "len" + V "fhl") 65280) 8) ;;
             "$a" ::= V "fh" + 2 ;;
             ASSERT (V "fh$b" <=? V "fh" + 2 &&? V "fh" + 2 + 2 <=? V "fh$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             SKIP) ;;
            CALL "pb_copy_in" [V "m" + 0, V "m$b", V "m$e", V "m0" + 0, V "m0$b", V "m0$e", V "off", V "len"] ;;
            IF (G "ret_pb_copy_in" <? 0) (
              "err" ::= -1 ;;
              "go" ::= 0) (
              ("$a" ::= V "fh" + 6 ;;
               ASSERT (V "fh$b" <=? V "fh" + 6 &&? V "fh" + 6 + 2 <=? V "fh$e") ;;
               "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (BV.band 16 (V "x") 65280) 8) ;;
               "$a" ::= V "fh" + 6 ;;
               ASSERT (V "fh$b" <=? V "fh" + 6 &&? V "fh" + 6 + 2 <=? V "fh$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               SKIP) ;;
              ("$v" ::= 0 ;;
               "$a" ::= V "fh" + 10 ;;
               ASSERT (V "fh$b" <=? V "fh" + 10 &&? V "fh" + 10 + 2 <=? V "fh$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               SKIP) ;;
              CALL "sum16" [V "m" + 0, V "m$b", V "m$e", V "fhl"] ;;
              ("$v" ::= G "ret_sum16" ;;
               "$a" ::= V "fh" + 10 ;;
               ASSERT (V "fh$b" <=? V "fh" + 10 &&? V "fh" + 10 + 2 <=? V "fh$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               SKIP) ;;
              ("$v" ::= V "m" ;;
               "$a" ::= V "nx" + 0 ;;
               ASSERT (V "nx$b" <=? V "nx" + 0 &&? V "nx" + 0 + 8 <=? V "nx$e") ;;
               "mbase"⟦V "$a"⟧ ::= V "m$b" ;;
               "mend"⟦V "$a"⟧ ::= V "m$e" ;;
               "mem"⟦V "$a"⟧ ::= V "$v" ;;
               "mem"⟦V "$a" + 1⟧ ::= 0 ;;
               "mem"⟦V "$a" + 2⟧ ::= 0 ;;
               "mem"⟦V "$a" + 3⟧ ::= 0 ;;
               "mem"⟦V "$a" + 4⟧ ::= 0 ;;
               "mem"⟦V "$a" + 5⟧ ::= 0 ;;
               "mem"⟦V "$a" + 6⟧ ::= 0 ;;
               "mem"⟦V "$a" + 7⟧ ::= 0 ;;
               SKIP) ;;
              ("nx" ::= V "m" + 16 ;;
               "nx$b" ::= V "m$b" ;;
               "nx$e" ::= V "m$e") ;;
              "off" ::= V "off" + V "len" ;;
              "$a" ::= V "ip" + 2 ;;
              ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
              "il" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)))) ;;
        WHEN (V "err" ==? 0) (
          ("m" ::= V "m0" + 0 ;;
           "m$b" ::= V "m0$b" ;;
           "m$e" ::= V "m0$e") ;;
          ("$a" ::= V "ip" + 2 ;;
           ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
           "il" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          CALL "pb_trim" [V "m" + 0, V "m$b", V "m$e", V "hb" + V "fl0" - V "il"] ;;
          (("$a" ::= V "m" + 56 ;;
            ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
          ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (BV.band 16 (V "x") 65280) 8) ;;
           "$a" ::= V "ip" + 2 ;;
           ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           SKIP) ;;
          ("$a" ::= V "ip" + 6 ;;
           ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (BV.bor 16 (V "x") 8192) 255) 8) (BV.lshr 16 (BV.band 16 (BV.bor 16 (V "x") 8192) 65280) 8) ;;
           "$a" ::= V "ip" + 6 ;;
           ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           SKIP) ;;
          ("$v" ::= 0 ;;
           "$a" ::= V "ip" + 10 ;;
           ASSERT (V "ip$b" <=? V "ip" + 10 &&? V "ip" + 10 + 2 <=? V "ip$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           SKIP) ;;
          CALL "sum16" [V "m" + 0, V "m$b", V "m$e", V "hb"] ;;
          "$v" ::= G "ret_sum16" ;;
          "$a" ::= V "ip" + 10 ;;
          ASSERT (V "ip$b" <=? V "ip" + 10 &&? V "ip" + 10 + 2 <=? V "ip$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          SKIP) ;;
        ("m" ::= V "m0" + 0 ;;
         "m$b" ::= V "m0$b" ;;
         "m$e" ::= V "m0$e") ;;
        WHILE (V "m" !=? 0) (
          ("$a" ::= V "m" + 16 ;;
           ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 8 <=? V "m$e") ;;
           "m0" ::= A "mem" (V "$a") ;;
           "m0$b" ::= A "mbase" (V "$a") ;;
           "m0$e" ::= A "mend" (V "$a")) ;;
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
          IF (V "err" ==? 0) (
            CALL "wire_out" [V "so" + 0, V "so$b", V "so$e", V "m" + 0, V "m$b", V "m$e"]) (
            CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"]) ;;
          "m" ::= V "m0" + 0 ;;
          "m$b" ::= V "m0$b" ;;
          "m$e" ::= V "m0$e")))) ;;
  G "ret_net_output" ::= V "err" ;;
  RET

def sum16Body : Cmd :=
  "odd" ::= 0 ;;
  "sum" ::= 0 ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
  "rem" ::= BV.cast 64 (V "ml") ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "data" ::= A "mem" (V "$a") ;;
   "data$b" ::= A "mbase" (V "$a") ;;
   "data$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "rem" ==? 0) (
    G "ret_sum16" ::= 65535 ;;
    RET) ;;
  WHEN (V "len" <? V "rem") ("rem" ::= V "len") ;;
  "acc" ::= 0 ;;
  WHEN (BV.band 64 (V "data") 1 !=? 0) (
    "odd" ::= 1 ;;
    ("$a" ::= V "data" + 0 ;;
     ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 1 <=? V "data$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "acc" ::= BV.shl 64 (V "x") 8 ;;
    ("data" ::= V "data" + 1 ;;
     "data$b" ::= V "data$b" ;;
     "data$e" ::= V "data$e") ;;
    "rem" ::= BV.sub 64 (V "rem") 1) ;;
  "swap" ::= V "odd" ;;
  "go" ::= 1 ;;
  WHEN (BV.band 64 (V "data") 2 !=? 0) (
    IF (V "rem" <? 2) (
      "go" ::= 0) (
      ("$a" ::= V "data" + 0 ;;
       ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 2 <=? V "data$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "acc" ::= BV.add 64 (V "acc") (V "x") ;;
      ("data" ::= V "data" + 2 ;;
       "data$b" ::= V "data$b" ;;
       "data$e" ::= V "data$e") ;;
      "rem" ::= BV.sub 64 (V "rem") 2)) ;;
  WHEN (V "go" ==? 1) (
    WHILE (V "rem" >=? 64) (
      ((("$a" ::= V "data" + 0 ;;
         ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 4 ;;
         ASSERT (V "data$b" <=? V "data" + 4 &&? V "data" + 4 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 8 ;;
         ASSERT (V "data$b" <=? V "data" + 8 &&? V "data" + 8 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 12 ;;
         ASSERT (V "data$b" <=? V "data" + 12 &&? V "data" + 12 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 16 ;;
         ASSERT (V "data$b" <=? V "data" + 16 &&? V "data" + 16 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 20 ;;
         ASSERT (V "data$b" <=? V "data" + 20 &&? V "data" + 20 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 24 ;;
         ASSERT (V "data$b" <=? V "data" + 24 &&? V "data" + 24 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 28 ;;
         ASSERT (V "data$b" <=? V "data" + 28 &&? V "data" + 28 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 32 ;;
         ASSERT (V "data$b" <=? V "data" + 32 &&? V "data" + 32 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 36 ;;
         ASSERT (V "data$b" <=? V "data" + 36 &&? V "data" + 36 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 40 ;;
         ASSERT (V "data$b" <=? V "data" + 40 &&? V "data" + 40 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 44 ;;
         ASSERT (V "data$b" <=? V "data" + 44 &&? V "data" + 44 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 48 ;;
         ASSERT (V "data$b" <=? V "data" + 48 &&? V "data" + 48 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 52 ;;
         ASSERT (V "data$b" <=? V "data" + 52 &&? V "data" + 52 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 56 ;;
         ASSERT (V "data$b" <=? V "data" + 56 &&? V "data" + 56 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 60 ;;
         ASSERT (V "data$b" <=? V "data" + 60 &&? V "data" + 60 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        SKIP) ;;
       "data" ::= V "data" + 64 ;;
       "data$b" ::= V "data$b" ;;
       "data$e" ::= V "data$e") ;;
      "rem" ::= BV.sub 64 (V "rem") 64 ;;
      WHEN (BV.band 64 (V "acc") 13835058055282163712 !=? 0) (
        WHEN (V "swap" !=? 0) (
          "acc" ::= BV.add 64 (BV.shl 64 (V "acc") 8) (BV.lshr 64 (V "acc") 56)) ;;
        "sum" ::= BV.add 64 (V "sum") (BV.lshr 64 (V "acc") 32) ;;
        "sum" ::= BV.add 64 (V "sum") (BV.band 64 (V "acc") 4294967295) ;;
        "acc" ::= 0)) ;;
    WHEN (BV.band 64 (V "rem") 32 !=? 0) (
      (("$a" ::= V "data" + 0 ;;
        ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 4 ;;
        ASSERT (V "data$b" <=? V "data" + 4 &&? V "data" + 4 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 8 ;;
        ASSERT (V "data$b" <=? V "data" + 8 &&? V "data" + 8 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 12 ;;
        ASSERT (V "data$b" <=? V "data" + 12 &&? V "data" + 12 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 16 ;;
        ASSERT (V "data$b" <=? V "data" + 16 &&? V "data" + 16 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 20 ;;
        ASSERT (V "data$b" <=? V "data" + 20 &&? V "data" + 20 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 24 ;;
        ASSERT (V "data$b" <=? V "data" + 24 &&? V "data" + 24 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 28 ;;
        ASSERT (V "data$b" <=? V "data" + 28 &&? V "data" + 28 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       SKIP) ;;
      "data" ::= V "data" + 32 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e") ;;
    WHEN (BV.band 64 (V "rem") 16 !=? 0) (
      (("$a" ::= V "data" + 0 ;;
        ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 4 ;;
        ASSERT (V "data$b" <=? V "data" + 4 &&? V "data" + 4 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 8 ;;
        ASSERT (V "data$b" <=? V "data" + 8 &&? V "data" + 8 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 12 ;;
        ASSERT (V "data$b" <=? V "data" + 12 &&? V "data" + 12 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       SKIP) ;;
      "data" ::= V "data" + 16 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e") ;;
    WHEN (BV.band 64 (V "rem") 8 !=? 0) (
      (("$a" ::= V "data" + 0 ;;
        ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 4 ;;
        ASSERT (V "data$b" <=? V "data" + 4 &&? V "data" + 4 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       SKIP) ;;
      "data" ::= V "data" + 8 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e") ;;
    WHEN (BV.band 64 (V "rem") 4 !=? 0) (
      (("$a" ::= V "data" + 0 ;;
        ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       SKIP) ;;
      "data" ::= V "data" + 4 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e") ;;
    WHEN (BV.band 64 (V "rem") 2 !=? 0) (
      ("$a" ::= V "data" + 0 ;;
       ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 2 <=? V "data$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "acc" ::= BV.add 64 (V "acc") (V "x") ;;
      "data" ::= V "data" + 2 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e")) ;;
  WHEN (BV.band 64 (V "rem") 1 !=? 0) (
    ("$a" ::= V "data" + 0 ;;
     ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 1 <=? V "data$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "acc" ::= BV.add 64 (V "acc") (V "x") ;;
    "odd" ::= 1 - V "odd") ;;
  WHEN (V "swap" !=? 0) (
    "acc" ::= BV.add 64 (BV.shl 64 (V "acc") 8) (BV.lshr 64 (V "acc") 56)) ;;
  "sum" ::= BV.add 64 (V "sum") (BV.add 64 (BV.lshr 64 (V "acc") 32) (BV.band 64 (V "acc") 4294967295)) ;;
  "sum" ::= BV.add 64 (BV.lshr 64 (V "sum") 32) (BV.band 64 (V "sum") 4294967295) ;;
  "fa" ::= BV.cast 32 (BV.add 64 (BV.add 64 (BV.lshr 64 (V "sum") 48) (BV.band 64 (BV.lshr 64 (V "sum") 32) 65535)) (BV.add 64 (BV.band 64 (BV.lshr 64 (V "sum") 16) 65535) (BV.band 64 (V "sum") 65535))) ;;
  "fa" ::= BV.add 32 (BV.lshr 32 (V "fa") 16) (BV.band 32 (V "fa") 65535) ;;
  "fa" ::= BV.add 32 (BV.lshr 32 (V "fa") 16) (BV.band 32 (V "fa") 65535) ;;
  G "ret_sum16" ::= BV.cast 16 (BV.compl 32 (V "fa")) ;;
  RET

def wire_outBody : Cmd :=
  ("$a" ::= G "h_lg" + 8 ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 8 &&? G "h_lg" + 8 + 8 <=? G "h_lg$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "k" <? 16) (
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
    ("$v" ::= V "x" ;;
     "$a" ::= G "h_lg" + (16 + 16 * V "k") ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + (16 + 16 * V "k") &&? G "h_lg" + (16 + 16 * V "k") + 8 <=? G "h_lg$e") ;;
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
     "$a" ::= G "h_lg" + (24 + 16 * V "k") ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + (24 + 16 * V "k") &&? G "h_lg" + (24 + 16 * V "k") + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "$v" ::= V "k" + 1 ;;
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
  CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"]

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

def pb_copy_inBody : Cmd :=
  (("$a" ::= V "n" + 32 ;;
    ASSERT (V "n$b" <=? V "n" + 32 &&? V "n" + 32 + 4 <=? V "n$e") ;;
    "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (V "f") 1 !=? 0) (
     ("$a" ::= V "n" + 88 ;;
      ASSERT (V "n$b" <=? V "n" + 88 &&? V "n" + 88 + 8 <=? V "n$e") ;;
      "e" ::= A "mem" (V "$a") ;;
      "e$b" ::= A "mbase" (V "$a") ;;
      "e$e" ::= A "mend" (V "$a")) ;;
     (("$a" ::= V "n" + 36 ;;
       ASSERT (V "n$b" <=? V "n" + 36 &&? V "n" + 36 + 4 <=? V "n$e") ;;
       "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
     ("$a" ::= V "n" + 48 ;;
      ASSERT (V "n$b" <=? V "n" + 48 &&? V "n" + 48 + 8 <=? V "n$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     "room" ::= V "e" + V "sz" - V "d") (
     (("$a" ::= V "n" + 36 ;;
       ASSERT (V "n$b" <=? V "n" + 36 &&? V "n" + 36 + 4 <=? V "n$e") ;;
       "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
     ("$a" ::= V "n" + 48 ;;
      ASSERT (V "n$b" <=? V "n" + 48 &&? V "n" + 48 + 8 <=? V "n$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     "room" ::= V "n" + 96 + V "sz" - V "d")) ;;
  (("$a" ::= V "n" + 56 ;;
    ASSERT (V "n$b" <=? V "n" + 56 &&? V "n" + 56 + 4 <=? V "n$e") ;;
    "nl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "nl" >=? 2147483648) ("nl" ::= V "nl" - 4294967296)) ;;
  WHEN (V "room" - V "nl" <? V "len") (
    G "ret_pb_copy_in" ::= -1 ;;
    RET) ;;
  ("$a" ::= V "n" + 48 ;;
   ASSERT (V "n$b" <=? V "n" + 48 &&? V "n" + 48 + 8 <=? V "n$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "n" + 56 ;;
    ASSERT (V "n$b" <=? V "n" + 56 &&? V "n" + 56 + 4 <=? V "n$e") ;;
    "nl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "nl" >=? 2147483648) ("nl" ::= V "nl" - 4294967296)) ;;
  ("t" ::= V "d" + V "nl" ;;
   "t$b" ::= V "d$b" ;;
   "t$e" ::= V "d$e") ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  ("s" ::= V "s" + V "off" ;;
   "s$b" ::= V "s$b" ;;
   "s$e" ::= V "s$e") ;;
  CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "s" + 0, V "s$b", V "s$e", BV.cast 64 (V "len")] ;;
  (("$a" ::= V "n" + 56 ;;
    ASSERT (V "n$b" <=? V "n" + 56 &&? V "n" + 56 + 4 <=? V "n$e") ;;
    "nl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "nl" >=? 2147483648) ("nl" ::= V "nl" - 4294967296)) ;;
  ("$v" ::= V "nl" + V "len" ;;
   "$a" ::= V "n" + 56 ;;
   ASSERT (V "n$b" <=? V "n" + 56 &&? V "n" + 56 + 4 <=? V "n$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_pb_copy_in" ::= 0 ;;
  RET

def pb_trimBody : Cmd :=
  WHEN (V "m" ==? 0) RET ;;
  IF (V "len" >=? 0) (
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("d" ::= V "d" + V "len" ;;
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
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
    "$v" ::= V "l" - V "len" ;;
    "$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    "len" ::= -V "len" ;;
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
    "$v" ::= V "l" - V "len" ;;
    "$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP)

/-- The output of the 32-bit network protocol (`net_output` of
the library code), fragmenting what exceeds the interface. The harness
sets the interface size to `68 + 4 (in[0] % 32)`, puts the input from byte 2
into a fresh packet buffer, its data `in[1] % 16` bytes into the storage and
cut at the storage end, sets the length field to the buffer length in host
order, and sends it. Its link routine logs the length and a digest of each
packet (the first 16) and releases it; then the result, the packet count and
the datagram counter are logged. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_pb_get" : GVar), ("ret_pb_get$b" : GVar), ("ret_pb_get$e" : GVar), ("ret_g_alloc" : GVar), ("ret_g_alloc$b" : GVar), ("ret_g_alloc$e" : GVar), ("ret_ring_del" : GVar), ("ret_ring_ins" : GVar), ("ret_net_output" : GVar), ("ret_sum16" : GVar), ("ret_wire_out" : GVar), ("ret_digest" : GVar), ("ret_pb_put" : GVar), ("ret_pb_copy_in" : GVar), ("ret_pb_trim" : GVar), ("h_kind" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar)]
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
    (("main", proc [] [("a" : Var), ("b" : Var), ("k" : Var), ("mtu" : Var), ("x" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("$a" : Var), ("$v" : Var)] mainBody) : PName × Proc),
    (("pb_get", proc ["s", "s$b", "s$e"] [("fl" : Var), ("mtu" : Var), ("na" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("f" : Var), ("f$b" : Var), ("f$e" : Var), ("u" : Var), ("u$b" : Var), ("u$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("$a" : Var), ("$v" : Var)] pb_getBody) : PName × Proc),
    (("g_alloc", proc ["sz"] ["r", "r$b", "r$e", "$a", "$v"] g_allocBody) : PName × Proc),
    (("ring_del", proc ["e", "e$b", "e$e"] ["x", "x$b", "x$e", "y", "y$b", "y$e", "z", "z$b", "z$e", "$a", "$v"] ring_delBody) : PName × Proc),
    (("ring_ins", proc ["e", "e$b", "e$e", "h", "h$b", "h$e"] ["x", "x$b", "x$e", "$a", "$v"] ring_insBody) : PName × Proc),
    (("net_output", proc ["so", "so$b", "so$e", "m0", "m0$b", "m0$e"] [("hb" : Var), ("len" : Var), ("off" : Var), ("err" : Var), ("x" : Var), ("id" : Var), ("mtu" : Var), ("fhl" : Var), ("fl0" : Var), ("il" : Var), ("go" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("ip" : Var), ("ip$b" : Var), ("ip$e" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("fh" : Var), ("fh$b" : Var), ("fh$e" : Var), ("nx" : Var), ("nx$b" : Var), ("nx$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("$a" : Var), ("$v" : Var)] net_outputBody) : PName × Proc),
    (("sum16", proc ["m", "m$b", "m$e", "len"] ["odd", "swap", "sum", "acc", "ml", "rem", "x", "go", "fa", "data", "data$b", "data$e", "$a", "$v"] sum16Body) : PName × Proc),
    (("wire_out", proc ["so", "so$b", "so$e", "m", "m$b", "m$e"] ["k", "x", "d", "d$b", "d$e", "$a", "$v"] wire_outBody) : PName × Proc),
    (("digest", proc ["p", "p$b", "p$e", "k"] ["h", "i", "x", "$a", "$v"] digestBody) : PName × Proc),
    (("pb_put", proc ["m", "m$b", "m$e"] ["f", "na", "e", "e$b", "e$e", "c", "c$b", "c$e", "fq", "fq$b", "fq$e", "$a", "$v"] pb_putBody) : PName × Proc),
    (("pb_copy_in", proc ["n", "n$b", "n$e", "m", "m$b", "m$e", "off", "len"] [("f" : Var), ("sz" : Var), ("room" : Var), ("nl" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("$a" : Var), ("$v" : Var)] pb_copy_inBody) : PName × Proc),
    (("pb_trim", proc ["m", "m$b", "m$e", "len"] ["l", "d", "d$b", "d$e", "$a", "$v"] pb_trimBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T8534
