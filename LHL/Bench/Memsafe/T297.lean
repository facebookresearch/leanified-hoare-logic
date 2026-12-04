/-
  memsafe benchmark `memsafe_297`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T297Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause WITH PCRE2-exception
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T297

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
  (CALL "galloc" [64] ;;
   (G "g_extra" ::= G "ret_galloc" + 0 ;;
    G "g_extra$b" ::= G "ret_galloc$b" ;;
    G "g_extra$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 0 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 0 &&? G "g_extra" + 0 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 1 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 1 &&? G "g_extra" + 1 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 2 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 2 &&? G "g_extra" + 2 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 3 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 3 &&? G "g_extra" + 3 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 4 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 4 &&? G "g_extra" + 4 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 5 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 5 &&? G "g_extra" + 5 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 6 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 6 &&? G "g_extra" + 6 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 7 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 7 &&? G "g_extra" + 7 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 8 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 8 &&? G "g_extra" + 8 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 9 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 9 &&? G "g_extra" + 9 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 10 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 10 &&? G "g_extra" + 10 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 11 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 11 &&? G "g_extra" + 11 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 12 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 12 &&? G "g_extra" + 12 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 13 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 13 &&? G "g_extra" + 13 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 14 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 14 &&? G "g_extra" + 14 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 15 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 15 &&? G "g_extra" + 15 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 16 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 16 &&? G "g_extra" + 16 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 17 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 17 &&? G "g_extra" + 17 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 18 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 18 &&? G "g_extra" + 18 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 19 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 19 &&? G "g_extra" + 19 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 20 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 20 &&? G "g_extra" + 20 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 21 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 21 &&? G "g_extra" + 21 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 22 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 22 &&? G "g_extra" + 22 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 23 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 23 &&? G "g_extra" + 23 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 24 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 24 &&? G "g_extra" + 24 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 25 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 25 &&? G "g_extra" + 25 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 26 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 26 &&? G "g_extra" + 26 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 27 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 27 &&? G "g_extra" + 27 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 28 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 28 &&? G "g_extra" + 28 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 29 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 29 &&? G "g_extra" + 29 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 30 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 30 &&? G "g_extra" + 30 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_extra" + 31 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 31 &&? G "g_extra" + 31 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 32 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 32 &&? G "g_extra" + 32 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 33 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 33 &&? G "g_extra" + 33 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 34 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 34 &&? G "g_extra" + 34 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 35 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 35 &&? G "g_extra" + 35 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 36 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 36 &&? G "g_extra" + 36 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 37 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 37 &&? G "g_extra" + 37 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 38 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 38 &&? G "g_extra" + 38 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 39 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 39 &&? G "g_extra" + 39 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 40 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 40 &&? G "g_extra" + 40 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 41 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 41 &&? G "g_extra" + 41 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 42 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 42 &&? G "g_extra" + 42 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 43 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 43 &&? G "g_extra" + 43 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 44 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 44 &&? G "g_extra" + 44 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 45 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 45 &&? G "g_extra" + 45 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 46 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 46 &&? G "g_extra" + 46 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_extra" + 47 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 47 &&? G "g_extra" + 47 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_extra" + 48 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 48 &&? G "g_extra" + 48 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_extra" + 49 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 49 &&? G "g_extra" + 49 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_extra" + 50 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 50 &&? G "g_extra" + 50 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_extra" + 51 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 51 &&? G "g_extra" + 51 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_extra" + 52 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 52 &&? G "g_extra" + 52 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_extra" + 53 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 53 &&? G "g_extra" + 53 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_extra" + 54 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 54 &&? G "g_extra" + 54 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_extra" + 55 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 55 &&? G "g_extra" + 55 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 4 ;;
    "$a" ::= G "g_extra" + 56 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 56 &&? G "g_extra" + 56 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 4 ;;
    "$a" ::= G "g_extra" + 57 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 57 &&? G "g_extra" + 57 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 4 ;;
    "$a" ::= G "g_extra" + 58 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 58 &&? G "g_extra" + 58 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 4 ;;
    "$a" ::= G "g_extra" + 59 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 59 &&? G "g_extra" + 59 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 5 ;;
    "$a" ::= G "g_extra" + 60 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 60 &&? G "g_extra" + 60 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 5 ;;
    "$a" ::= G "g_extra" + 61 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 61 &&? G "g_extra" + 61 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 5 ;;
    "$a" ::= G "g_extra" + 62 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 62 &&? G "g_extra" + 62 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 5 ;;
    "$a" ::= G "g_extra" + 63 ;;
    ASSERT (G "g_extra$b" <=? G "g_extra" + 63 &&? G "g_extra" + 63 + 1 <=? G "g_extra$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  CALL "malloc" [8] ;;
  (G "h_at" ::= G "ret_malloc" + 0 ;;
   G "h_at$b" ::= G "ret_malloc$b" ;;
   G "h_at$e" ::= G "ret_malloc$e") ;;
  CALL "check_text" [G "$in" + 0, G "$in$b", G "$in$e", G "$n", G "h_at" + 0, G "h_at$b", G "h_at$e"]

def check_textBody : Cmd :=
  ("q" ::= V "str" + 0 ;;
   "q$b" ::= V "str$b" ;;
   "q$e" ::= V "str$e") ;;
  WHILE (V "len" !=? 0) (
    ("$a" ::= V "q" + 0 ;;
     ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "len" ::= BV.sub 64 (V "len") 1 ;;
    WHEN (V "c" >=? 128) (
      WHEN (V "c" <? 192) (
        ("$v" ::= BV.sub 64 (V "q" - V "str") 0 ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        G "ret_check_text" ::= -22 ;;
        RET) ;;
      WHEN (V "c" >=? 254) (
        ("$v" ::= BV.sub 64 (V "q" - V "str") 0 ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        G "ret_check_text" ::= -23 ;;
        RET) ;;
      ("$a" ::= G "g_extra" + BV.band 32 (V "c") 63 ;;
       ASSERT (G "g_extra$b" <=? G "g_extra" + BV.band 32 (V "c") 63 &&? G "g_extra" + BV.band 32 (V "c") 63 + 1 <=? G "g_extra$e") ;;
       "ab" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "len" <? V "ab") (
        ("$v" ::= V "q" - V "str" ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        "t" ::= BV.sub 64 (V "ab") (V "len") ;;
        WHEN (V "t" ==? 1) (
          G "ret_check_text" ::= (Expr.lit (-3)) ;;
          RET) ;;
        WHEN (V "t" ==? 2) (
          G "ret_check_text" ::= (Expr.lit (-4)) ;;
          RET) ;;
        WHEN (V "t" ==? 3) (
          G "ret_check_text" ::= (Expr.lit (-5)) ;;
          RET) ;;
        WHEN (V "t" ==? 4) (
          G "ret_check_text" ::= (Expr.lit (-6)) ;;
          RET) ;;
        WHEN (V "t" ==? 5) (
          G "ret_check_text" ::= (Expr.lit (-7)) ;;
          RET)) ;;
      "len" ::= BV.sub 64 (V "len") (V "ab") ;;
      ("q" ::= V "q" + 1 ;;
       "q$b" ::= V "q$b" ;;
       "q$e" ::= V "q$e") ;;
      ("$a" ::= V "q" + 0 ;;
       ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
       "d" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (BV.band 32 (V "d") 192 !=? 128) (
        ("$v" ::= BV.sub 64 (V "q" - V "str") 1 ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        G "ret_check_text" ::= (Expr.lit (-8)) ;;
        RET) ;;
      IF (V "ab" ==? 1) (
        WHEN (BV.band 32 (V "c") 62 ==? 0) (
          ("$v" ::= BV.sub 64 (V "q" - V "str") 1 ;;
           "$a" ::= V "err_at" + 0 ;;
           ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          G "ret_check_text" ::= (Expr.lit (-17)) ;;
          RET)) (
        IF (V "ab" ==? 2) (
          (("q" ::= V "q" + 1 ;;
            "q$b" ::= V "q$b" ;;
            "q$e" ::= V "q$e") ;;
           ("$a" ::= V "q" + 0 ;;
            ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (BV.band 32 (V "t") 192 !=? 128) (
             ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
              "$a" ::= V "err_at" + 0 ;;
              ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
             G "ret_check_text" ::= (Expr.lit (-9)) ;;
             RET)) ;;
          WHEN (V "c" ==? 224 &&? BV.band 32 (V "d") 32 ==? 0) (
            ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
             "$a" ::= V "err_at" + 0 ;;
             ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            G "ret_check_text" ::= (Expr.lit (-18)) ;;
            RET) ;;
          WHEN (V "c" ==? 237 &&? V "d" >=? 160) (
            ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
             "$a" ::= V "err_at" + 0 ;;
             ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            G "ret_check_text" ::= -16 ;;
            RET)) (
          IF (V "ab" ==? 3) (
            (("q" ::= V "q" + 1 ;;
              "q$b" ::= V "q$b" ;;
              "q$e" ::= V "q$e") ;;
             ("$a" ::= V "q" + 0 ;;
              ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (BV.band 32 (V "t") 192 !=? 128) (
               ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
                "$a" ::= V "err_at" + 0 ;;
                ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               G "ret_check_text" ::= (Expr.lit (-9)) ;;
               RET)) ;;
            (("q" ::= V "q" + 1 ;;
              "q$b" ::= V "q$b" ;;
              "q$e" ::= V "q$e") ;;
             ("$a" ::= V "q" + 0 ;;
              ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (BV.band 32 (V "t") 192 !=? 128) (
               ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
                "$a" ::= V "err_at" + 0 ;;
                ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               G "ret_check_text" ::= (Expr.lit (-10)) ;;
               RET)) ;;
            WHEN (V "c" ==? 240 &&? BV.band 32 (V "d") 48 ==? 0) (
              ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
               "$a" ::= V "err_at" + 0 ;;
               ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              G "ret_check_text" ::= (Expr.lit (-19)) ;;
              RET) ;;
            WHEN (V "c" >? 244 ||? V "c" ==? 244 &&? V "d" >? 143) (
              ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
               "$a" ::= V "err_at" + 0 ;;
               ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              G "ret_check_text" ::= -15 ;;
              RET)) (
            IF (V "ab" ==? 4) (
              (("q" ::= V "q" + 1 ;;
                "q$b" ::= V "q$b" ;;
                "q$e" ::= V "q$e") ;;
               ("$a" ::= V "q" + 0 ;;
                ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                "t" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (BV.band 32 (V "t") 192 !=? 128) (
                 ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
                  "$a" ::= V "err_at" + 0 ;;
                  ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) ;;
                 G "ret_check_text" ::= (Expr.lit (-9)) ;;
                 RET)) ;;
              (("q" ::= V "q" + 1 ;;
                "q$b" ::= V "q$b" ;;
                "q$e" ::= V "q$e") ;;
               ("$a" ::= V "q" + 0 ;;
                ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                "t" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (BV.band 32 (V "t") 192 !=? 128) (
                 ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
                  "$a" ::= V "err_at" + 0 ;;
                  ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) ;;
                 G "ret_check_text" ::= (Expr.lit (-10)) ;;
                 RET)) ;;
              (("q" ::= V "q" + 1 ;;
                "q$b" ::= V "q$b" ;;
                "q$e" ::= V "q$e") ;;
               ("$a" ::= V "q" + 0 ;;
                ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                "t" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (BV.band 32 (V "t") 192 !=? 128) (
                 ("$v" ::= BV.sub 64 (V "q" - V "str") 4 ;;
                  "$a" ::= V "err_at" + 0 ;;
                  ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) ;;
                 G "ret_check_text" ::= (Expr.lit (-11)) ;;
                 RET)) ;;
              WHEN (V "c" ==? 248 &&? BV.band 32 (V "d") 56 ==? 0) (
                ("$v" ::= BV.sub 64 (V "q" - V "str") 4 ;;
                 "$a" ::= V "err_at" + 0 ;;
                 ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                 "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                 "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                 "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                 "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                 "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                 SKIP) ;;
                G "ret_check_text" ::= (Expr.lit (-20)) ;;
                RET)) (
              WHEN (V "ab" ==? 5) (
                (("q" ::= V "q" + 1 ;;
                  "q$b" ::= V "q$b" ;;
                  "q$e" ::= V "q$e") ;;
                 ("$a" ::= V "q" + 0 ;;
                  ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (BV.band 32 (V "t") 192 !=? 128) (
                   ("$v" ::= BV.sub 64 (V "q" - V "str") 2 ;;
                    "$a" ::= V "err_at" + 0 ;;
                    ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) ;;
                   G "ret_check_text" ::= (Expr.lit (-9)) ;;
                   RET)) ;;
                (("q" ::= V "q" + 1 ;;
                  "q$b" ::= V "q$b" ;;
                  "q$e" ::= V "q$e") ;;
                 ("$a" ::= V "q" + 0 ;;
                  ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (BV.band 32 (V "t") 192 !=? 128) (
                   ("$v" ::= BV.sub 64 (V "q" - V "str") 3 ;;
                    "$a" ::= V "err_at" + 0 ;;
                    ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) ;;
                   G "ret_check_text" ::= (Expr.lit (-10)) ;;
                   RET)) ;;
                (("q" ::= V "q" + 1 ;;
                  "q$b" ::= V "q$b" ;;
                  "q$e" ::= V "q$e") ;;
                 ("$a" ::= V "q" + 0 ;;
                  ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (BV.band 32 (V "t") 192 !=? 128) (
                   ("$v" ::= BV.sub 64 (V "q" - V "str") 4 ;;
                    "$a" ::= V "err_at" + 0 ;;
                    ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) ;;
                   G "ret_check_text" ::= (Expr.lit (-11)) ;;
                   RET)) ;;
                (("q" ::= V "q" + 1 ;;
                  "q$b" ::= V "q$b" ;;
                  "q$e" ::= V "q$e") ;;
                 ("$a" ::= V "q" + 0 ;;
                  ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (BV.band 32 (V "t") 192 !=? 128) (
                   ("$v" ::= BV.sub 64 (V "q" - V "str") 5 ;;
                    "$a" ::= V "err_at" + 0 ;;
                    ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) ;;
                   G "ret_check_text" ::= (Expr.lit (-12)) ;;
                   RET)) ;;
                WHEN (V "c" ==? 252 &&? BV.band 32 (V "d") 60 ==? 0) (
                  ("$v" ::= BV.sub 64 (V "q" - V "str") 5 ;;
                   "$a" ::= V "err_at" + 0 ;;
                   ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                   SKIP) ;;
                  G "ret_check_text" ::= (Expr.lit (-21)) ;;
                  RET)))))) ;;
      WHEN (V "ab" >? 3) (
        ("$v" ::= BV.sub 64 (V "q" - V "str") (V "ab") ;;
         "$a" ::= V "err_at" + 0 ;;
         ASSERT (V "err_at$b" <=? V "err_at" + 0 &&? V "err_at" + 0 + 8 <=? V "err_at$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        IF (V "ab" ==? 4) (
          G "ret_check_text" ::= -13 ;;
          RET) (
          G "ret_check_text" ::= -14 ;;
          RET))) ;;
    "q" ::= V "q" + 1 ;;
    "q$b" ::= V "q$b" ;;
    "q$e" ::= V "q$e") ;;
  G "ret_check_text" ::= 0 ;;
  RET

/-- The checker of the library code on the whole input: the input in an
exact-size buffer, an 8-byte cell for the offset of the character at fault,
then the call. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_check_text" : GVar), ("g_extra" : GVar), ("g_extra$b" : GVar), ("g_extra$e" : GVar), ("h_at" : GVar), ("h_at$b" : GVar), ("h_at$e" : GVar)]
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
    ("check_text", proc ["str", "str$b", "str$e", "len", "err_at", "err_at$b", "err_at$e"] ["c", "ab", "d", "t", "q", "q$b", "q$e", "$a", "$v"] check_textBody)]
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

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T297
