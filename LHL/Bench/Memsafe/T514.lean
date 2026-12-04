/-
  memsafe benchmark `memsafe_514`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T514Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Zlib
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T514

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
  ((CALL "galloc" [19] ;;
    (G "g_order" ::= G "ret_galloc" + 0 ;;
     G "g_order$b" ::= G "ret_galloc$b" ;;
     G "g_order$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 16 ;;
     "$a" ::= G "g_order" + 0 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 0 &&? G "g_order" + 0 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 17 ;;
     "$a" ::= G "g_order" + 1 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 1 &&? G "g_order" + 1 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 18 ;;
     "$a" ::= G "g_order" + 2 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 2 &&? G "g_order" + 2 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_order" + 3 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 3 &&? G "g_order" + 3 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_order" + 4 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 4 &&? G "g_order" + 4 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 7 ;;
     "$a" ::= G "g_order" + 5 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 5 &&? G "g_order" + 5 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 9 ;;
     "$a" ::= G "g_order" + 6 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 6 &&? G "g_order" + 6 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_order" + 7 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 7 &&? G "g_order" + 7 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_order" + 8 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 8 &&? G "g_order" + 8 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_order" + 9 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 9 &&? G "g_order" + 9 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 11 ;;
     "$a" ::= G "g_order" + 10 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 10 &&? G "g_order" + 10 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_order" + 11 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 11 &&? G "g_order" + 11 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_order" + 12 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 12 &&? G "g_order" + 12 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_order" + 13 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 13 &&? G "g_order" + 13 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 13 ;;
     "$a" ::= G "g_order" + 14 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 14 &&? G "g_order" + 14 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_order" + 15 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 15 &&? G "g_order" + 15 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 14 ;;
     "$a" ::= G "g_order" + 16 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 16 &&? G "g_order" + 16 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_order" + 17 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 17 &&? G "g_order" + 17 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 15 ;;
     "$a" ::= G "g_order" + 18 ;;
     ASSERT (G "g_order$b" <=? G "g_order" + 18 &&? G "g_order" + 18 + 1 <=? G "g_order$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [30] ;;
    (G "g_len_extra" ::= G "ret_galloc" + 0 ;;
     G "g_len_extra$b" ::= G "ret_galloc$b" ;;
     G "g_len_extra$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_extra" + 0 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 0 &&? G "g_len_extra" + 0 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_extra" + 1 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 1 &&? G "g_len_extra" + 1 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_extra" + 2 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 2 &&? G "g_len_extra" + 2 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_extra" + 3 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 3 &&? G "g_len_extra" + 3 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_extra" + 4 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 4 &&? G "g_len_extra" + 4 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_extra" + 5 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 5 &&? G "g_len_extra" + 5 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_extra" + 6 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 6 &&? G "g_len_extra" + 6 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_extra" + 7 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 7 &&? G "g_len_extra" + 7 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_len_extra" + 8 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 8 &&? G "g_len_extra" + 8 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_len_extra" + 9 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 9 &&? G "g_len_extra" + 9 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_len_extra" + 10 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 10 &&? G "g_len_extra" + 10 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_len_extra" + 11 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 11 &&? G "g_len_extra" + 11 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_len_extra" + 12 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 12 &&? G "g_len_extra" + 12 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_len_extra" + 13 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 13 &&? G "g_len_extra" + 13 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_len_extra" + 14 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 14 &&? G "g_len_extra" + 14 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_len_extra" + 15 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 15 &&? G "g_len_extra" + 15 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_len_extra" + 16 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 16 &&? G "g_len_extra" + 16 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_len_extra" + 17 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 17 &&? G "g_len_extra" + 17 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_len_extra" + 18 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 18 &&? G "g_len_extra" + 18 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_len_extra" + 19 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 19 &&? G "g_len_extra" + 19 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_len_extra" + 20 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 20 &&? G "g_len_extra" + 20 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_len_extra" + 21 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 21 &&? G "g_len_extra" + 21 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_len_extra" + 22 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 22 &&? G "g_len_extra" + 22 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_len_extra" + 23 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 23 &&? G "g_len_extra" + 23 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_len_extra" + 24 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 24 &&? G "g_len_extra" + 24 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_len_extra" + 25 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 25 &&? G "g_len_extra" + 25 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_len_extra" + 26 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 26 &&? G "g_len_extra" + 26 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_len_extra" + 27 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 27 &&? G "g_len_extra" + 27 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_extra" + 28 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 28 &&? G "g_len_extra" + 28 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 127 ;;
     "$a" ::= G "g_len_extra" + 29 ;;
     ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + 29 &&? G "g_len_extra" + 29 + 1 <=? G "g_len_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [60] ;;
    (G "g_len_base" ::= G "ret_galloc" + 0 ;;
     G "g_len_base$b" ::= G "ret_galloc$b" ;;
     G "g_len_base$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_len_base" + 0 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 0 &&? G "g_len_base" + 0 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_len_base" + 2 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 2 &&? G "g_len_base" + 2 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_len_base" + 4 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 4 &&? G "g_len_base" + 4 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_len_base" + 6 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 6 &&? G "g_len_base" + 6 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 7 ;;
     "$a" ::= G "g_len_base" + 8 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 8 &&? G "g_len_base" + 8 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_len_base" + 10 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 10 &&? G "g_len_base" + 10 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 9 ;;
     "$a" ::= G "g_len_base" + 12 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 12 &&? G "g_len_base" + 12 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_len_base" + 14 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 14 &&? G "g_len_base" + 14 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 11 ;;
     "$a" ::= G "g_len_base" + 16 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 16 &&? G "g_len_base" + 16 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 13 ;;
     "$a" ::= G "g_len_base" + 18 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 18 &&? G "g_len_base" + 18 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 15 ;;
     "$a" ::= G "g_len_base" + 20 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 20 &&? G "g_len_base" + 20 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 17 ;;
     "$a" ::= G "g_len_base" + 22 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 22 &&? G "g_len_base" + 22 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 19 ;;
     "$a" ::= G "g_len_base" + 24 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 24 &&? G "g_len_base" + 24 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 23 ;;
     "$a" ::= G "g_len_base" + 26 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 26 &&? G "g_len_base" + 26 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 27 ;;
     "$a" ::= G "g_len_base" + 28 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 28 &&? G "g_len_base" + 28 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 31 ;;
     "$a" ::= G "g_len_base" + 30 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 30 &&? G "g_len_base" + 30 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 35 ;;
     "$a" ::= G "g_len_base" + 32 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 32 &&? G "g_len_base" + 32 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 43 ;;
     "$a" ::= G "g_len_base" + 34 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 34 &&? G "g_len_base" + 34 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 51 ;;
     "$a" ::= G "g_len_base" + 36 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 36 &&? G "g_len_base" + 36 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 59 ;;
     "$a" ::= G "g_len_base" + 38 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 38 &&? G "g_len_base" + 38 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 67 ;;
     "$a" ::= G "g_len_base" + 40 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 40 &&? G "g_len_base" + 40 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 83 ;;
     "$a" ::= G "g_len_base" + 42 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 42 &&? G "g_len_base" + 42 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 99 ;;
     "$a" ::= G "g_len_base" + 44 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 44 &&? G "g_len_base" + 44 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 115 ;;
     "$a" ::= G "g_len_base" + 46 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 46 &&? G "g_len_base" + 46 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 131 ;;
     "$a" ::= G "g_len_base" + 48 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 48 &&? G "g_len_base" + 48 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 163 ;;
     "$a" ::= G "g_len_base" + 50 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 50 &&? G "g_len_base" + 50 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 195 ;;
     "$a" ::= G "g_len_base" + 52 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 52 &&? G "g_len_base" + 52 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 227 ;;
     "$a" ::= G "g_len_base" + 54 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 54 &&? G "g_len_base" + 54 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 258 ;;
     "$a" ::= G "g_len_base" + 56 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 56 &&? G "g_len_base" + 56 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_len_base" + 58 ;;
     ASSERT (G "g_len_base$b" <=? G "g_len_base" + 58 &&? G "g_len_base" + 58 + 2 <=? G "g_len_base$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [30] ;;
    (G "g_far_extra" ::= G "ret_galloc" + 0 ;;
     G "g_far_extra$b" ::= G "ret_galloc$b" ;;
     G "g_far_extra$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_far_extra" + 0 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 0 &&? G "g_far_extra" + 0 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_far_extra" + 1 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 1 &&? G "g_far_extra" + 1 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_far_extra" + 2 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 2 &&? G "g_far_extra" + 2 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "g_far_extra" + 3 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 3 &&? G "g_far_extra" + 3 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_far_extra" + 4 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 4 &&? G "g_far_extra" + 4 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_far_extra" + 5 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 5 &&? G "g_far_extra" + 5 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_far_extra" + 6 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 6 &&? G "g_far_extra" + 6 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_far_extra" + 7 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 7 &&? G "g_far_extra" + 7 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_far_extra" + 8 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 8 &&? G "g_far_extra" + 8 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_far_extra" + 9 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 9 &&? G "g_far_extra" + 9 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_far_extra" + 10 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 10 &&? G "g_far_extra" + 10 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "g_far_extra" + 11 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 11 &&? G "g_far_extra" + 11 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_far_extra" + 12 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 12 &&? G "g_far_extra" + 12 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_far_extra" + 13 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 13 &&? G "g_far_extra" + 13 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_far_extra" + 14 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 14 &&? G "g_far_extra" + 14 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_far_extra" + 15 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 15 &&? G "g_far_extra" + 15 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 7 ;;
     "$a" ::= G "g_far_extra" + 16 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 16 &&? G "g_far_extra" + 16 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 7 ;;
     "$a" ::= G "g_far_extra" + 17 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 17 &&? G "g_far_extra" + 17 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_far_extra" + 18 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 18 &&? G "g_far_extra" + 18 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 8 ;;
     "$a" ::= G "g_far_extra" + 19 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 19 &&? G "g_far_extra" + 19 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 9 ;;
     "$a" ::= G "g_far_extra" + 20 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 20 &&? G "g_far_extra" + 20 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 9 ;;
     "$a" ::= G "g_far_extra" + 21 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 21 &&? G "g_far_extra" + 21 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_far_extra" + 22 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 22 &&? G "g_far_extra" + 22 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_far_extra" + 23 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 23 &&? G "g_far_extra" + 23 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 11 ;;
     "$a" ::= G "g_far_extra" + 24 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 24 &&? G "g_far_extra" + 24 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 11 ;;
     "$a" ::= G "g_far_extra" + 25 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 25 &&? G "g_far_extra" + 25 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_far_extra" + 26 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 26 &&? G "g_far_extra" + 26 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_far_extra" + 27 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 27 &&? G "g_far_extra" + 27 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 13 ;;
     "$a" ::= G "g_far_extra" + 28 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 28 &&? G "g_far_extra" + 28 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 13 ;;
     "$a" ::= G "g_far_extra" + 29 ;;
     ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + 29 &&? G "g_far_extra" + 29 + 1 <=? G "g_far_extra$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [60] ;;
   (G "g_far_base" ::= G "ret_galloc" + 0 ;;
    G "g_far_base$b" ::= G "ret_galloc$b" ;;
    G "g_far_base$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_far_base" + 0 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 0 &&? G "g_far_base" + 0 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_far_base" + 2 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 2 &&? G "g_far_base" + 2 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_far_base" + 4 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 4 &&? G "g_far_base" + 4 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 4 ;;
    "$a" ::= G "g_far_base" + 6 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 6 &&? G "g_far_base" + 6 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 5 ;;
    "$a" ::= G "g_far_base" + 8 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 8 &&? G "g_far_base" + 8 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 7 ;;
    "$a" ::= G "g_far_base" + 10 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 10 &&? G "g_far_base" + 10 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 9 ;;
    "$a" ::= G "g_far_base" + 12 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 12 &&? G "g_far_base" + 12 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 13 ;;
    "$a" ::= G "g_far_base" + 14 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 14 &&? G "g_far_base" + 14 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 17 ;;
    "$a" ::= G "g_far_base" + 16 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 16 &&? G "g_far_base" + 16 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 25 ;;
    "$a" ::= G "g_far_base" + 18 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 18 &&? G "g_far_base" + 18 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 33 ;;
    "$a" ::= G "g_far_base" + 20 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 20 &&? G "g_far_base" + 20 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_far_base" + 22 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 22 &&? G "g_far_base" + 22 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 65 ;;
    "$a" ::= G "g_far_base" + 24 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 24 &&? G "g_far_base" + 24 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_far_base" + 26 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 26 &&? G "g_far_base" + 26 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 129 ;;
    "$a" ::= G "g_far_base" + 28 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 28 &&? G "g_far_base" + 28 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 193 ;;
    "$a" ::= G "g_far_base" + 30 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 30 &&? G "g_far_base" + 30 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 257 ;;
    "$a" ::= G "g_far_base" + 32 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 32 &&? G "g_far_base" + 32 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 385 ;;
    "$a" ::= G "g_far_base" + 34 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 34 &&? G "g_far_base" + 34 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 513 ;;
    "$a" ::= G "g_far_base" + 36 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 36 &&? G "g_far_base" + 36 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 769 ;;
    "$a" ::= G "g_far_base" + 38 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 38 &&? G "g_far_base" + 38 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 1025 ;;
    "$a" ::= G "g_far_base" + 40 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 40 &&? G "g_far_base" + 40 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 1537 ;;
    "$a" ::= G "g_far_base" + 42 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 42 &&? G "g_far_base" + 42 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 2049 ;;
    "$a" ::= G "g_far_base" + 44 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 44 &&? G "g_far_base" + 44 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 3073 ;;
    "$a" ::= G "g_far_base" + 46 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 46 &&? G "g_far_base" + 46 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 4097 ;;
    "$a" ::= G "g_far_base" + 48 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 48 &&? G "g_far_base" + 48 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 6145 ;;
    "$a" ::= G "g_far_base" + 50 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 50 &&? G "g_far_base" + 50 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 8193 ;;
    "$a" ::= G "g_far_base" + 52 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 52 &&? G "g_far_base" + 52 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 12289 ;;
    "$a" ::= G "g_far_base" + 54 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 54 &&? G "g_far_base" + 54 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 16385 ;;
    "$a" ::= G "g_far_base" + 56 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 56 &&? G "g_far_base" + 56 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 24577 ;;
    "$a" ::= G "g_far_base" + 58 ;;
    ASSERT (G "g_far_base$b" <=? G "g_far_base" + 58 &&? G "g_far_base" + 58 + 2 <=? G "g_far_base$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   SKIP) ;;
  (CALL "galloc" [64] ;;
   (G "g_poly" ::= G "ret_galloc" + 0 ;;
    G "g_poly$b" ::= G "ret_galloc$b" ;;
    G "g_poly$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_poly" + 0 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 0 &&? G "g_poly" + 0 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 498536548 ;;
    "$a" ::= G "g_poly" + 4 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 4 &&? G "g_poly" + 4 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 997073096 ;;
    "$a" ::= G "g_poly" + 8 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 8 &&? G "g_poly" + 8 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 651767980 ;;
    "$a" ::= G "g_poly" + 12 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 12 &&? G "g_poly" + 12 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 1994146192 ;;
    "$a" ::= G "g_poly" + 16 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 16 &&? G "g_poly" + 16 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 1802195444 ;;
    "$a" ::= G "g_poly" + 20 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 20 &&? G "g_poly" + 20 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 1303535960 ;;
    "$a" ::= G "g_poly" + 24 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 24 &&? G "g_poly" + 24 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 1342533948 ;;
    "$a" ::= G "g_poly" + 28 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 28 &&? G "g_poly" + 28 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 3988292384 ;;
    "$a" ::= G "g_poly" + 32 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 32 &&? G "g_poly" + 32 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 4027552580 ;;
    "$a" ::= G "g_poly" + 36 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 36 &&? G "g_poly" + 36 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 3604390888 ;;
    "$a" ::= G "g_poly" + 40 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 40 &&? G "g_poly" + 40 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 3412177804 ;;
    "$a" ::= G "g_poly" + 44 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 44 &&? G "g_poly" + 44 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2607071920 ;;
    "$a" ::= G "g_poly" + 48 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 48 &&? G "g_poly" + 48 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2262029012 ;;
    "$a" ::= G "g_poly" + 52 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 52 &&? G "g_poly" + 52 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2685067896 ;;
    "$a" ::= G "g_poly" + 56 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 56 &&? G "g_poly" + 56 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 3183342108 ;;
    "$a" ::= G "g_poly" + 60 ;;
    ASSERT (G "g_poly$b" <=? G "g_poly" + 60 &&? G "g_poly" + 60 + 4 <=? G "g_poly$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_cap" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "malloc" [G "h_cap"] ;;
    (G "h_out" ::= G "ret_malloc" + 0 ;;
     G "h_out$b" ::= G "ret_malloc$b" ;;
     G "h_out$e" ::= G "ret_malloc$e") ;;
    CALL "malloc" [4] ;;
    (G "h_len" ::= G "ret_malloc" + 0 ;;
     G "h_len$b" ::= G "ret_malloc$b" ;;
     G "h_len$e" ::= G "ret_malloc$e") ;;
    ("$v" ::= G "h_cap" ;;
     "$a" ::= G "h_len" + 0 ;;
     ASSERT (G "h_len$b" <=? G "h_len" + 0 &&? G "h_len" + 0 + 4 <=? G "h_len$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    CALL "unpack_headed" [G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_len" + 0, G "h_len$b", G "h_len$e", G "$in" + 1, G "$in$b", G "$in$e", BV.cast 32 (G "$n" - 1)] ;;
    G "h_r" ::= G "ret_unpack_headed")

def get_u16Body : Cmd :=
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "lo" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "p" + 1 ;;
   ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
   "hi" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_get_u16" ::= BV.bor 32 (V "lo") (BV.shl 32 (V "hi") 8) ;;
  RET

def set_static_codesBody : Cmd :=
  ("i" ::= 0 ;;
   WHILE (V "i" <? 16) (
     ("$a" ::= V "a" + 0 ;;
      "$v" ::= 32 ;;
      ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "q" + 2 * V "i" ;;
      ASSERT (V "q$b" <=? V "q" + 2 * V "i" &&? V "q" + 2 * V "i" + 2 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "i" ::= V "i" + 1)) ;;
  ("$v" ::= 24 ;;
   "$a" ::= V "a" + (0 + 2 * 7) ;;
   ASSERT (V "a$b" <=? V "a" + (0 + 2 * 7) &&? V "a" + (0 + 2 * 7) + 2 <=? V "a$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= 152 ;;
   "$a" ::= V "a" + (0 + 2 * 8) ;;
   ASSERT (V "a$b" <=? V "a" + (0 + 2 * 8) &&? V "a" + (0 + 2 * 8) + 2 <=? V "a$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= 112 ;;
   "$a" ::= V "a" + (0 + 2 * 9) ;;
   ASSERT (V "a$b" <=? V "a" + (0 + 2 * 9) &&? V "a" + (0 + 2 * 9) + 2 <=? V "a$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("i" ::= 0 ;;
   WHILE (V "i" <? 24) (
     ("$a" ::= V "a" + 32 ;;
      "$v" ::= 576 ;;
      ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$v" ::= 256 + V "i" ;;
      "$a" ::= V "q" + 2 * V "i" ;;
      ASSERT (V "q$b" <=? V "q" + 2 * V "i" &&? V "q" + 2 * V "i" + 2 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "i" ::= V "i" + 1)) ;;
  ("i" ::= 0 ;;
   WHILE (V "i" <? 144) (
     ("$a" ::= V "a" + 32 ;;
      "$v" ::= 576 ;;
      ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$v" ::= V "i" ;;
      "$a" ::= V "q" + 2 * (24 + V "i") ;;
      ASSERT (V "q$b" <=? V "q" + 2 * (24 + V "i") &&? V "q" + 2 * (24 + V "i") + 2 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "i" ::= V "i" + 1)) ;;
  ("i" ::= 0 ;;
   WHILE (V "i" <? 8) (
     ("$a" ::= V "a" + 32 ;;
      "$v" ::= 576 ;;
      ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$v" ::= 280 + V "i" ;;
      "$a" ::= V "q" + 2 * (24 + 144 + V "i") ;;
      ASSERT (V "q$b" <=? V "q" + 2 * (24 + 144 + V "i") &&? V "q" + 2 * (24 + 144 + V "i") + 2 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "i" ::= V "i" + 1)) ;;
  ("i" ::= 0 ;;
   WHILE (V "i" <? 112) (
     ("$a" ::= V "a" + 32 ;;
      "$v" ::= 576 ;;
      ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$v" ::= 144 + V "i" ;;
      "$a" ::= V "q" + 2 * (24 + 144 + 8 + V "i") ;;
      ASSERT (V "q$b" <=? V "q" + 2 * (24 + 144 + 8 + V "i") &&? V "q" + 2 * (24 + 144 + 8 + V "i") + 2 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "i" ::= V "i" + 1)) ;;
  ("$v" ::= 285 ;;
   "$a" ::= V "a" + 608 ;;
   ASSERT (V "a$b" <=? V "a" + 608 &&? V "a" + 608 + 4 <=? V "a$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("i" ::= 0 ;;
   WHILE (V "i" <? 16) (
     ("$a" ::= V "b" + 0 ;;
      "$v" ::= 32 ;;
      ASSERT (V "$v" >=? 0 &&? V "b$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "b$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "q" + 2 * V "i" ;;
      ASSERT (V "q$b" <=? V "q" + 2 * V "i" &&? V "q" + 2 * V "i" + 2 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "i" ::= V "i" + 1)) ;;
  ("$v" ::= 32 ;;
   "$a" ::= V "b" + (0 + 2 * 5) ;;
   ASSERT (V "b$b" <=? V "b" + (0 + 2 * 5) &&? V "b" + (0 + 2 * 5) + 2 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("i" ::= 0 ;;
   WHILE (V "i" <? 32) (
     ("$a" ::= V "b" + 32 ;;
      "$v" ::= 576 ;;
      ASSERT (V "$v" >=? 0 &&? V "b$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "b$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$v" ::= V "i" ;;
      "$a" ::= V "q" + 2 * V "i" ;;
      ASSERT (V "q$b" <=? V "q" + 2 * V "i" &&? V "q" + 2 * V "i" + 2 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "i" ::= V "i" + 1)) ;;
  "$v" ::= 29 ;;
  "$a" ::= V "b" + 608 ;;
  ASSERT (V "b$b" <=? V "b" + 608 &&? V "b" + 608 + 4 <=? V "b$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def make_codeBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [32] ;;
   ("first" ::= G "ret_alloca" + 0 ;;
    "first$b" ::= G "ret_alloca$b" ;;
    "first$e" ::= G "ret_alloca$e") ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 16) (
     ("$a" ::= V "tr" + 0 ;;
      "$v" ::= 32 ;;
      ASSERT (V "$v" >=? 0 &&? V "tr$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "tr$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "q" + 2 * V "i" ;;
      ASSERT (V "q$b" <=? V "q" + 2 * V "i" &&? V "q" + 2 * V "i" + 2 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "i" ::= BV.add 32 (V "i") 1) ;;
   ("$v" ::= -1 ;;
    "$a" ::= V "tr" + 608 ;;
    ASSERT (V "tr$b" <=? V "tr" + 608 &&? V "tr" + 608 + 4 <=? V "tr$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "k") (
     ("$a" ::= V "ln" + V "i" ;;
      ASSERT (V "ln$b" <=? V "ln" + V "i" &&? V "ln" + V "i" + 1 <=? V "ln$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" !=? 0) (
       ("$v" ::= V "i" ;;
        "$a" ::= V "tr" + 608 ;;
        ASSERT (V "tr$b" <=? V "tr" + 608 &&? V "tr" + 608 + 4 <=? V "tr$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       ("$a" ::= V "ln" + V "i" ;;
        ASSERT (V "ln$b" <=? V "ln" + V "i" &&? V "ln" + V "i" + 1 <=? V "ln$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$a" ::= V "tr" + 0 ;;
        "$v" ::= 32 ;;
        ASSERT (V "$v" >=? 0 &&? V "tr$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "tr$e") ;;
        "q" ::= V "$a" ;;
        "q$b" ::= V "$a" ;;
        "q$e" ::= V "$a" + V "$v") ;;
       ("$a" ::= V "q" + 2 * V "c" ;;
        ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       "$v" ::= V "x" + 1 ;;
       "$a" ::= V "q" + 2 * V "c" ;;
       ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
     "i" ::= BV.add 32 (V "i") 1) ;;
   "room" ::= 1 ;;
   "ncodes" ::= 0 ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 16) (
     ("$a" ::= V "tr" + 0 ;;
      "$v" ::= 32 ;;
      ASSERT (V "$v" >=? 0 &&? V "tr$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "tr$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$a" ::= V "q" + 2 * V "i" ;;
      ASSERT (V "q$b" <=? V "q" + 2 * V "i" &&? V "q" + 2 * V "i" + 2 <=? V "q$e") ;;
      "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     WHEN (V "room" <? V "used") (
       G "ret_make_code" ::= -3 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "room" ::= BV.mul 32 2 (BV.sub 32 (V "room") (V "used")) ;;
     ("$v" ::= V "ncodes" ;;
      "$a" ::= V "first" + 2 * V "i" ;;
      ASSERT (V "first$b" <=? V "first" + 2 * V "i" &&? V "first" + 2 * V "i" + 2 <=? V "first$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "ncodes" ::= BV.add 32 (V "ncodes") (V "used") ;;
     "i" ::= BV.add 32 (V "i") 1) ;;
   WHEN (V "ncodes" >? 1 &&? V "room" >? 0) (
     G "ret_make_code" ::= -3 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "ncodes" ==? 1) (
     ("$a" ::= V "tr" + (0 + 2 * 1) ;;
      ASSERT (V "tr$b" <=? V "tr" + (0 + 2 * 1) &&? V "tr" + (0 + 2 * 1) + 2 <=? V "tr$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     WHEN (V "x" !=? 1) (
       G "ret_make_code" ::= -3 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "k") (
     ("$a" ::= V "ln" + V "i" ;;
      ASSERT (V "ln$b" <=? V "ln" + V "i" &&? V "ln" + V "i" + 1 <=? V "ln$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" !=? 0) (
       ("$a" ::= V "ln" + V "i" ;;
        ASSERT (V "ln$b" <=? V "ln" + V "i" &&? V "ln" + V "i" + 1 <=? V "ln$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$a" ::= V "first" + 2 * V "c" ;;
        ASSERT (V "first$b" <=? V "first" + 2 * V "c" &&? V "first" + 2 * V "c" + 2 <=? V "first$e") ;;
        "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       ("$v" ::= V "o" + 1 ;;
        "$a" ::= V "first" + 2 * V "c" ;;
        ASSERT (V "first$b" <=? V "first" + 2 * V "c" &&? V "first" + 2 * V "c" + 2 <=? V "first$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        SKIP) ;;
       ("$a" ::= V "tr" + 32 ;;
        "$v" ::= 576 ;;
        ASSERT (V "$v" >=? 0 &&? V "tr$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "tr$e") ;;
        "q" ::= V "$a" ;;
        "q$b" ::= V "$a" ;;
        "q$e" ::= V "$a" + V "$v") ;;
       "$v" ::= V "i" ;;
       "$a" ::= V "q" + 2 * V "o" ;;
       ASSERT (V "q$b" <=? V "q" + 2 * V "o" &&? V "q" + 2 * V "o" + 2 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
     "i" ::= BV.add 32 (V "i") 1) ;;
   WHEN (V "ncodes" ==? 1) (
     ("$v" ::= 2 ;;
      "$a" ::= V "tr" + (0 + 2 * 1) ;;
      ASSERT (V "tr$b" <=? V "tr" + (0 + 2 * 1) &&? V "tr" + (0 + 2 * 1) + 2 <=? V "tr$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     (("$a" ::= V "tr" + 608 ;;
       ASSERT (V "tr$b" <=? V "tr" + 608 &&? V "tr" + 608 + 4 <=? V "tr$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "t" >=? 2147483648) ("t" ::= V "t" - 4294967296)) ;;
     "$v" ::= V "t" + 1 ;;
     "$a" ::= V "tr" + (32 + 2 * 1) ;;
     ASSERT (V "tr$b" <=? V "tr" + (32 + 2 * 1) &&? V "tr" + (32 + 2 * 1) + 2 <=? V "tr$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
   G "ret_make_code" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def fill_bitsBody : Cmd :=
  (("$a" ::= V "st" + 20 ;;
    ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
    "nb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "nb" >=? 2147483648) ("nb" ::= V "nb" - 4294967296)) ;;
  WHILE (V "nb" <? V "k") (
    ("$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
     "s" ::= A "mem" (V "$a") ;;
     "s$b" ::= A "mbase" (V "$a") ;;
     "s$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "st" + 8 ;;
     ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
     "se" ::= A "mem" (V "$a") ;;
     "se$b" ::= A "mbase" (V "$a") ;;
     "se$e" ::= A "mend" (V "$a")) ;;
    IF (V "s" !=? V "se") (
      ("$a" ::= V "st" + 0 ;;
       ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
       "s" ::= A "mem" (V "$a") ;;
       "s$b" ::= A "mbase" (V "$a") ;;
       "s$e" ::= A "mend" (V "$a")) ;;
      ("s1" ::= V "s" + 1 ;;
       "s1$b" ::= V "s$b" ;;
       "s1$e" ::= V "s$e") ;;
      ("$v" ::= V "s1" ;;
       "$a" ::= V "st" + 0 ;;
       ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "s1$b" ;;
       "mend"⟦V "$a"⟧ ::= V "s1$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      (("$a" ::= V "st" + 20 ;;
        ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
        "nb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "nb" >=? 2147483648) ("nb" ::= V "nb" - 4294967296)) ;;
      ("$a" ::= V "st" + 16 ;;
       ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
       "bb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "$v" ::= BV.bor 32 (V "bb") (BV.shl 32 (V "c") (V "nb")) ;;
      "$a" ::= V "st" + 16 ;;
      ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) (
      "$v" ::= 1 ;;
      "$a" ::= V "st" + 24 ;;
      ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 4 <=? V "st$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
    (("$a" ::= V "st" + 20 ;;
      ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
      "nb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "nb" >=? 2147483648) ("nb" ::= V "nb" - 4294967296)) ;;
    ("$v" ::= V "nb" + 8 ;;
     "$a" ::= V "st" + 20 ;;
     ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$a" ::= V "st" + 20 ;;
     ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
     "nb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "nb" >=? 2147483648) ("nb" ::= V "nb" - 4294967296))

def take_bitsBody : Cmd :=
  ("$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
   "bb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "r" ::= BV.cast 32 (BV.band 64 (V "bb") (BV.sub 64 (BV.shl 64 1 (V "k")) 1)) ;;
  ("$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
   "bb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= BV.lshr 32 (V "bb") (V "k") ;;
   "$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (("$a" ::= V "st" + 20 ;;
    ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
    "nb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "nb" >=? 2147483648) ("nb" ::= V "nb" - 4294967296)) ;;
  ("$v" ::= V "nb" - V "k" ;;
   "$a" ::= V "st" + 20 ;;
   ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_take_bits" ::= V "r" ;;
  RET

def need_bitsBody : Cmd :=
  CALL "fill_bits" [V "st" + 0, V "st$b", V "st$e", V "k"] ;;
  CALL "take_bits" [V "st" + 0, V "st$b", V "st$e", V "k"] ;;
  G "ret_need_bits" ::= G "ret_take_bits" ;;
  RET

def bits_plusBody : Cmd :=
  IF (V "k" !=? 0) (
    CALL "need_bits" [V "st" + 0, V "st$b", V "st$e", V "k"] ;;
    "x" ::= G "ret_need_bits") (
    "x" ::= 0) ;;
  G "ret_bits_plus" ::= BV.add 32 (V "b") (V "x") ;;
  RET

def next_symBody : Cmd :=
  "first" ::= 0 ;;
  "at" ::= 0 ;;
  "l" ::= 1 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    CALL "need_bits" [V "st" + 0, V "st$b", V "st$e", 1] ;;
    "at" ::= BV.add 32 (2 * V "at") (G "ret_need_bits") ;;
    WHEN (V "at" >=? 2147483648) ("at" ::= V "at" - 4294967296) ;;
    ("$a" ::= V "tr" + 0 ;;
     "$v" ::= 32 ;;
     ASSERT (V "$v" >=? 0 &&? V "tr$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "tr$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$a" ::= V "q" + 2 * V "l" ;;
     ASSERT (V "q$b" <=? V "q" + 2 * V "l" &&? V "q" + 2 * V "l" + 2 <=? V "q$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (V "at" <? V "c") (
      "go" ::= 0) (
      ("$a" ::= V "tr" + 0 ;;
       "$v" ::= 32 ;;
       ASSERT (V "$v" >=? 0 &&? V "tr$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "tr$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$a" ::= V "q" + 2 * V "l" ;;
       ASSERT (V "q$b" <=? V "q" + 2 * V "l" &&? V "q" + 2 * V "l" + 2 <=? V "q$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "first" ::= V "first" + V "c" ;;
      ("$a" ::= V "tr" + 0 ;;
       "$v" ::= 32 ;;
       ASSERT (V "$v" >=? 0 &&? V "tr$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "tr$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$a" ::= V "q" + 2 * V "l" ;;
       ASSERT (V "q$b" <=? V "q" + 2 * V "l" &&? V "q" + 2 * V "l" + 2 <=? V "q$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "at" ::= V "at" - V "c" ;;
      "l" ::= V "l" + 1)) ;;
  ("$a" ::= V "tr" + 32 ;;
   "$v" ::= 576 ;;
   ASSERT (V "$v" >=? 0 &&? V "tr$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "tr$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "q" + 2 * (V "first" + V "at") ;;
   ASSERT (V "q$b" <=? V "q" + 2 * (V "first" + V "at") &&? V "q" + 2 * (V "first" + V "at") + 2 <=? V "q$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  G "ret_next_sym" ::= V "c" ;;
  RET

def read_codesBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [320] ;;
   ("ln" ::= G "ret_alloca" + 0 ;;
    "ln$b" ::= G "ret_alloca$b" ;;
    "ln$e" ::= G "ret_alloca$e") ;;
   CALL "bits_plus" [V "st" + 0, V "st$b", V "st$e", 5, 257] ;;
   "n_lit" ::= G "ret_bits_plus" ;;
   CALL "bits_plus" [V "st" + 0, V "st$b", V "st$e", 5, 1] ;;
   "n_far" ::= G "ret_bits_plus" ;;
   CALL "bits_plus" [V "st" + 0, V "st$b", V "st$e", 4, 4] ;;
   "n_len" ::= G "ret_bits_plus" ;;
   WHEN (V "n_lit" >? 286 ||? V "n_far" >? 30) (
     G "ret_read_codes" ::= -3 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 19) (
     ("$v" ::= 0 ;;
      "$a" ::= V "ln" + V "i" ;;
      ASSERT (V "ln$b" <=? V "ln" + V "i" &&? V "ln" + V "i" + 1 <=? V "ln$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "i" ::= BV.add 32 (V "i") 1) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "n_len") (
     CALL "need_bits" [V "st" + 0, V "st$b", V "st$e", 3] ;;
     "cl" ::= G "ret_need_bits" ;;
     ("$a" ::= G "g_order" + V "i" ;;
      ASSERT (G "g_order$b" <=? G "g_order" + V "i" &&? G "g_order" + V "i" + 1 <=? G "g_order$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= V "cl" ;;
      "$a" ::= V "ln" + V "k" ;;
      ASSERT (V "ln$b" <=? V "ln" + V "k" &&? V "ln" + V "k" + 1 <=? V "ln$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "i" ::= BV.add 32 (V "i") 1) ;;
   CALL "make_code" [V "a" + 0, V "a$b", V "a$e", V "ln" + 0, V "ln$b", V "ln$e", 19] ;;
   "r" ::= G "ret_make_code" ;;
   WHEN (V "r" !=? 0) (
     G "ret_read_codes" ::= V "r" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("$a" ::= V "a" + 608 ;;
     ASSERT (V "a$b" <=? V "a" + 608 &&? V "a" + 608 + 4 <=? V "a$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "t" >=? 2147483648) ("t" ::= V "t" - 4294967296)) ;;
   WHEN (V "t" ==? -1) (
     G "ret_read_codes" ::= -3 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "m" ::= 0 ;;
   WHILE (V "m" <? BV.add 32 (V "n_lit") (V "n_far")) (
     CALL "next_sym" [V "st" + 0, V "st$b", V "st$e", V "a" + 0, V "a$b", V "a$e"] ;;
     "s" ::= G "ret_next_sym" ;;
     (("$a" ::= V "a" + 608 ;;
       ASSERT (V "a$b" <=? V "a" + 608 &&? V "a" + 608 + 4 <=? V "a$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "t" >=? 2147483648) ("t" ::= V "t" - 4294967296)) ;;
     WHEN (V "t" <? V "s") (
       G "ret_read_codes" ::= -3 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     IF (V "s" ==? 16) (
       WHEN (V "m" ==? 0) (
         G "ret_read_codes" ::= -3 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "ln" + BV.sub 32 (V "m") 1 ;;
        ASSERT (V "ln$b" <=? V "ln" + BV.sub 32 (V "m") 1 &&? V "ln" + BV.sub 32 (V "m") 1 + 1 <=? V "ln$e") ;;
        "s" ::= A "mem" (V "$a") + 256 * 0) ;;
       CALL "bits_plus" [V "st" + 0, V "st$b", V "st$e", 2, 3] ;;
       "rep" ::= G "ret_bits_plus") (
       IF (V "s" ==? 17) (
         "s" ::= 0 ;;
         CALL "bits_plus" [V "st" + 0, V "st$b", V "st$e", 3, 3] ;;
         "rep" ::= G "ret_bits_plus") (
         IF (V "s" ==? 18) (
           "s" ::= 0 ;;
           CALL "bits_plus" [V "st" + 0, V "st$b", V "st$e", 7, 11] ;;
           "rep" ::= G "ret_bits_plus") (
           "rep" ::= 1))) ;;
     WHEN (BV.sub 32 (BV.add 32 (V "n_lit") (V "n_far")) (V "m") <? V "rep") (
       G "ret_read_codes" ::= -3 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     WHILE (V "rep" !=? 0) (
       "rep" ::= BV.sub 32 (V "rep") 1 ;;
       ("$v" ::= V "s" ;;
        "$a" ::= V "ln" + V "m" ;;
        ASSERT (V "ln$b" <=? V "ln" + V "m" &&? V "ln" + V "m" + 1 <=? V "ln$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "m" ::= BV.add 32 (V "m") 1) ;;
     "rep" ::= BV.sub 32 (V "rep") 1) ;;
   ("$a" ::= V "ln" + 256 ;;
    ASSERT (V "ln$b" <=? V "ln" + 256 &&? V "ln" + 256 + 1 <=? V "ln$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "c" ==? 0) (
     G "ret_read_codes" ::= -3 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "make_code" [V "a" + 0, V "a$b", V "a$e", V "ln" + 0, V "ln$b", V "ln$e", V "n_lit"] ;;
   "r" ::= G "ret_make_code" ;;
   WHEN (V "r" !=? 0) (
     G "ret_read_codes" ::= V "r" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("lp" ::= V "ln" + V "n_lit" ;;
    "lp$b" ::= V "ln$b" ;;
    "lp$e" ::= V "ln$e") ;;
   CALL "make_code" [V "b" + 0, V "b$b", V "b$e", V "lp" + 0, V "lp$b", V "lp$e", V "n_far"] ;;
   "r" ::= G "ret_make_code" ;;
   WHEN (V "r" !=? 0) (
     G "ret_read_codes" ::= V "r" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   G "ret_read_codes" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def expand_blockBody : Cmd :=
  WHILE BExpr.tt (
    CALL "next_sym" [V "st" + 0, V "st$b", V "st$e", V "a" + 0, V "a$b", V "a$e"] ;;
    "s" ::= G "ret_next_sym" ;;
    (("$a" ::= V "st" + 24 ;;
      ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 4 <=? V "st$e") ;;
      "sh" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "sh" >=? 2147483648) ("sh" ::= V "sh" - 4294967296)) ;;
    WHEN (V "sh" !=? 0) (
      G "ret_expand_block" ::= -3 ;;
      RET) ;;
    IF (V "s" <? 256) (
      ("$a" ::= V "st" + 40 ;;
       ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
       "p" ::= A "mem" (V "$a") ;;
       "p$b" ::= A "mbase" (V "$a") ;;
       "p$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "st" + 48 ;;
       ASSERT (V "st$b" <=? V "st" + 48 &&? V "st" + 48 + 8 <=? V "st$e") ;;
       "pe" ::= A "mem" (V "$a") ;;
       "pe$b" ::= A "mbase" (V "$a") ;;
       "pe$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "p" ==? V "pe") (
        G "ret_expand_block" ::= -5 ;;
        RET) ;;
      ("$a" ::= V "st" + 40 ;;
       ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
       "p" ::= A "mem" (V "$a") ;;
       "p$b" ::= A "mbase" (V "$a") ;;
       "p$e" ::= A "mend" (V "$a")) ;;
      ("p1" ::= V "p" + 1 ;;
       "p1$b" ::= V "p$b" ;;
       "p1$e" ::= V "p$e") ;;
      ("$v" ::= V "p1" ;;
       "$a" ::= V "st" + 40 ;;
       ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "p1$b" ;;
       "mend"⟦V "$a"⟧ ::= V "p1$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      "$v" ::= V "s" ;;
      "$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      WHEN (V "s" ==? 256) (
        G "ret_expand_block" ::= 0 ;;
        RET) ;;
      (("$a" ::= V "a" + 608 ;;
        ASSERT (V "a$b" <=? V "a" + 608 &&? V "a" + 608 + 4 <=? V "a$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "t" >=? 2147483648) ("t" ::= V "t" - 4294967296)) ;;
      WHEN (V "t" <? V "s") (
        G "ret_expand_block" ::= -3 ;;
        RET) ;;
      WHEN (V "s" - 257 >? 28) (
        G "ret_expand_block" ::= -3 ;;
        RET) ;;
      (("$a" ::= V "b" + 608 ;;
        ASSERT (V "b$b" <=? V "b" + 608 &&? V "b" + 608 + 4 <=? V "b$e") ;;
        "tb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "tb" >=? 2147483648) ("tb" ::= V "tb" - 4294967296)) ;;
      WHEN (V "tb" ==? -1) (
        G "ret_expand_block" ::= -3 ;;
        RET) ;;
      "s" ::= V "s" - 257 ;;
      ("$a" ::= G "g_len_extra" + V "s" ;;
       ASSERT (G "g_len_extra$b" <=? G "g_len_extra" + V "s" &&? G "g_len_extra" + V "s" + 1 <=? G "g_len_extra$e") ;;
       "xb" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= G "g_len_base" + 2 * V "s" ;;
       ASSERT (G "g_len_base$b" <=? G "g_len_base" + 2 * V "s" &&? G "g_len_base" + 2 * V "s" + 2 <=? G "g_len_base$e") ;;
       "xv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      CALL "bits_plus" [V "st" + 0, V "st$b", V "st$e", V "xb", V "xv"] ;;
      "rep" ::= G "ret_bits_plus" ;;
      WHEN (V "rep" >=? 2147483648) ("rep" ::= V "rep" - 4294967296) ;;
      CALL "next_sym" [V "st" + 0, V "st$b", V "st$e", V "b" + 0, V "b$b", V "b$e"] ;;
      "far" ::= G "ret_next_sym" ;;
      (("$a" ::= V "b" + 608 ;;
        ASSERT (V "b$b" <=? V "b" + 608 &&? V "b" + 608 + 4 <=? V "b$e") ;;
        "tb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "tb" >=? 2147483648) ("tb" ::= V "tb" - 4294967296)) ;;
      WHEN (V "tb" <? V "far" ||? V "far" >? 29) (
        G "ret_expand_block" ::= -3 ;;
        RET) ;;
      ("$a" ::= G "g_far_extra" + V "far" ;;
       ASSERT (G "g_far_extra$b" <=? G "g_far_extra" + V "far" &&? G "g_far_extra" + V "far" + 1 <=? G "g_far_extra$e") ;;
       "xb" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= G "g_far_base" + 2 * V "far" ;;
       ASSERT (G "g_far_base$b" <=? G "g_far_base" + 2 * V "far" &&? G "g_far_base" + 2 * V "far" + 2 <=? G "g_far_base$e") ;;
       "xv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      CALL "bits_plus" [V "st" + 0, V "st$b", V "st$e", V "xb", V "xv"] ;;
      "back" ::= G "ret_bits_plus" ;;
      WHEN (V "back" >=? 2147483648) ("back" ::= V "back" - 4294967296) ;;
      ("$a" ::= V "st" + 40 ;;
       ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
       "p" ::= A "mem" (V "$a") ;;
       "p$b" ::= A "mbase" (V "$a") ;;
       "p$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "st" + 32 ;;
       ASSERT (V "st$b" <=? V "st" + 32 &&? V "st" + 32 + 8 <=? V "st$e") ;;
       "p0" ::= A "mem" (V "$a") ;;
       "p0$b" ::= A "mbase" (V "$a") ;;
       "p0$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "p" - V "p0" <? V "back") (
        G "ret_expand_block" ::= -3 ;;
        RET) ;;
      ("$a" ::= V "st" + 48 ;;
       ASSERT (V "st$b" <=? V "st" + 48 &&? V "st" + 48 + 8 <=? V "st$e") ;;
       "pe" ::= A "mem" (V "$a") ;;
       "pe$b" ::= A "mbase" (V "$a") ;;
       "pe$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "st" + 40 ;;
       ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
       "p" ::= A "mem" (V "$a") ;;
       "p$b" ::= A "mbase" (V "$a") ;;
       "p$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "pe" - V "p" <? V "rep") (
        G "ret_expand_block" ::= -5 ;;
        RET) ;;
      "i" ::= 0 ;;
      WHILE (V "i" <? V "rep") (
        ("$a" ::= V "st" + 40 ;;
         ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
         "p" ::= A "mem" (V "$a") ;;
         "p$b" ::= A "mbase" (V "$a") ;;
         "p$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "p" + (V "i" - V "back") ;;
         ASSERT (V "p$b" <=? V "p" + (V "i" - V "back") &&? V "p" + (V "i" - V "back") + 1 <=? V "p$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "st" + 40 ;;
         ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
         "p" ::= A "mem" (V "$a") ;;
         "p$b" ::= A "mbase" (V "$a") ;;
         "p$e" ::= A "mend" (V "$a")) ;;
        ("$v" ::= V "c" ;;
         "$a" ::= V "p" + V "i" ;;
         ASSERT (V "p$b" <=? V "p" + V "i" &&? V "p" + V "i" + 1 <=? V "p$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "i" ::= V "i" + 1) ;;
      ("$a" ::= V "st" + 40 ;;
       ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
       "p" ::= A "mem" (V "$a") ;;
       "p$b" ::= A "mbase" (V "$a") ;;
       "p$e" ::= A "mend" (V "$a")) ;;
      ("p" ::= V "p" + V "rep" ;;
       "p$b" ::= V "p$b" ;;
       "p$e" ::= V "p$e") ;;
      "$v" ::= V "p" ;;
      "$a" ::= V "st" + 40 ;;
      ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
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
      SKIP))

def copy_blockBody : Cmd :=
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "se" ::= A "mem" (V "$a") ;;
   "se$b" ::= A "mbase" (V "$a") ;;
   "se$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "se" - V "s" <? 4) (
    G "ret_copy_block" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  CALL "get_u16" [V "s" + 0, V "s$b", V "s$e"] ;;
  "n" ::= G "ret_get_u16" ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  CALL "get_u16" [V "s" + 2, V "s$b", V "s$e"] ;;
  "inv" ::= G "ret_get_u16" ;;
  WHEN (V "n" !=? BV.band 32 (BV.compl 32 (V "inv")) 65535) (
    G "ret_copy_block" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  ("s" ::= V "s" + 4 ;;
   "s$b" ::= V "s$b" ;;
   "s$e" ::= V "s$e") ;;
  ("$v" ::= V "s" ;;
   "$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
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
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "se" ::= A "mem" (V "$a") ;;
   "se$b" ::= A "mbase" (V "$a") ;;
   "se$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "se" - V "s" <? V "n") (
    G "ret_copy_block" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "st" + 48 ;;
   ASSERT (V "st$b" <=? V "st" + 48 &&? V "st" + 48 + 8 <=? V "st$e") ;;
   "pe" ::= A "mem" (V "$a") ;;
   "pe$b" ::= A "mbase" (V "$a") ;;
   "pe$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "st" + 40 ;;
   ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "pe" - V "p" <? V "n") (
    G "ret_copy_block" ::= -5 ;;
    RET) ;;
  WHILE (V "n" !=? 0) (
    "n" ::= BV.sub 32 (V "n") 1 ;;
    ("$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
     "s" ::= A "mem" (V "$a") ;;
     "s$b" ::= A "mbase" (V "$a") ;;
     "s$e" ::= A "mend" (V "$a")) ;;
    ("s1" ::= V "s" + 1 ;;
     "s1$b" ::= V "s$b" ;;
     "s1$e" ::= V "s$e") ;;
    ("$v" ::= V "s1" ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "s1$b" ;;
     "mend"⟦V "$a"⟧ ::= V "s1$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "st" + 40 ;;
     ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    ("p1" ::= V "p" + 1 ;;
     "p1$b" ::= V "p$b" ;;
     "p1$e" ::= V "p$e") ;;
    ("$v" ::= V "p1" ;;
     "$a" ::= V "st" + 40 ;;
     ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "p1$b" ;;
     "mend"⟦V "$a"⟧ ::= V "p1$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= V "c" ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  "n" ::= BV.sub 32 (V "n") 1 ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "st" + 20 ;;
   ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_copy_block" ::= 0 ;;
  RET

def static_blockBody : Cmd :=
  CALL "set_static_codes" [V "st" + 56, V "st$b", V "st$e", V "st" + 668, V "st$b", V "st$e"] ;;
  CALL "expand_block" [V "st" + 0, V "st$b", V "st$e", V "st" + 56, V "st$b", V "st$e", V "st" + 668, V "st$b", V "st$e"] ;;
  G "ret_static_block" ::= G "ret_expand_block" ;;
  RET

def coded_blockBody : Cmd :=
  CALL "read_codes" [V "st" + 0, V "st$b", V "st$e", V "st" + 56, V "st$b", V "st$e", V "st" + 668, V "st$b", V "st$e"] ;;
  "r" ::= G "ret_read_codes" ;;
  WHEN (V "r" !=? 0) (
    G "ret_coded_block" ::= V "r" ;;
    RET) ;;
  CALL "expand_block" [V "st" + 0, V "st$b", V "st$e", V "st" + 56, V "st$b", V "st$e", V "st" + 668, V "st$b", V "st$e"] ;;
  G "ret_coded_block" ::= G "ret_expand_block" ;;
  RET

def unpackBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1280] ;;
   ("st" ::= G "ret_alloca" + 0 ;;
    "st$b" ::= G "ret_alloca$b" ;;
    "st$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "src" ;;
    "$a" ::= V "st" + 0 ;;
    ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "src$b" ;;
    "mend"⟦V "$a"⟧ ::= V "src$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$a" ::= V "st" + 0 ;;
    ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
    "s" ::= A "mem" (V "$a") ;;
    "s$b" ::= A "mbase" (V "$a") ;;
    "s$e" ::= A "mend" (V "$a")) ;;
   ("se" ::= V "s" + V "src_len" ;;
    "se$b" ::= V "s$b" ;;
    "se$e" ::= V "s$e") ;;
   ("$v" ::= V "se" ;;
    "$a" ::= V "st" + 8 ;;
    ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "se$b" ;;
    "mend"⟦V "$a"⟧ ::= V "se$e" ;;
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
    "$a" ::= V "st" + 16 ;;
    ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "st" + 20 ;;
    ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "st" + 24 ;;
    ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 4 <=? V "st$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= V "dst" ;;
    "$a" ::= V "st" + 40 ;;
    ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "dst$b" ;;
    "mend"⟦V "$a"⟧ ::= V "dst$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$a" ::= V "st" + 40 ;;
    ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   ("$v" ::= V "p" ;;
    "$a" ::= V "st" + 32 ;;
    ASSERT (V "st$b" <=? V "st" + 32 &&? V "st" + 32 + 8 <=? V "st$e") ;;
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
   ("$a" ::= V "st" + 40 ;;
    ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "dst_len" + 0 ;;
    ASSERT (V "dst_len$b" <=? V "dst_len" + 0 &&? V "dst_len" + 0 + 4 <=? V "dst_len$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("pe" ::= V "p" + V "n" ;;
    "pe$b" ::= V "p$b" ;;
    "pe$e" ::= V "p$e") ;;
   ("$v" ::= V "pe" ;;
    "$a" ::= V "st" + 48 ;;
    ASSERT (V "st$b" <=? V "st" + 48 &&? V "st" + 48 + 8 <=? V "st$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "pe$b" ;;
    "mend"⟦V "$a"⟧ ::= V "pe$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   "final" ::= 0 ;;
   WHILE (V "final" ==? 0) (
     CALL "need_bits" [V "st" + 0, V "st$b", V "st$e", 1] ;;
     "final" ::= G "ret_need_bits" ;;
     CALL "need_bits" [V "st" + 0, V "st$b", V "st$e", 2] ;;
     "kind" ::= G "ret_need_bits" ;;
     IF (V "kind" ==? 0) (
       CALL "copy_block" [V "st" + 0, V "st$b", V "st$e"] ;;
       "r" ::= G "ret_copy_block") (
       IF (V "kind" ==? 1) (
         CALL "static_block" [V "st" + 0, V "st$b", V "st$e"] ;;
         "r" ::= G "ret_static_block") (
         IF (V "kind" ==? 2) (
           CALL "coded_block" [V "st" + 0, V "st$b", V "st$e"] ;;
           "r" ::= G "ret_coded_block") (
           "r" ::= -3))) ;;
     WHEN (V "r" !=? 0) (
       G "ret_unpack" ::= V "r" ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   (("$a" ::= V "st" + 24 ;;
     ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 4 <=? V "st$e") ;;
     "sh" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "sh" >=? 2147483648) ("sh" ::= V "sh" - 4294967296)) ;;
   WHEN (V "sh" !=? 0) (
     G "ret_unpack" ::= -3 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "st" + 40 ;;
    ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "st" + 32 ;;
    ASSERT (V "st$b" <=? V "st" + 32 &&? V "st" + 32 + 8 <=? V "st$e") ;;
    "p0" ::= A "mem" (V "$a") ;;
    "p0$b" ::= A "mbase" (V "$a") ;;
    "p0$e" ::= A "mend" (V "$a")) ;;
   ("$v" ::= V "p" - V "p0" ;;
    "$a" ::= V "dst_len" + 0 ;;
    ASSERT (V "dst_len$b" <=? V "dst_len" + 0 &&? V "dst_len" + 0 + 4 <=? V "dst_len$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_unpack" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def sum_polyBody : Cmd :=
  "r" ::= 4294967295 ;;
  WHEN (V "k" ==? 0) (
    G "ret_sum_poly" ::= 0 ;;
    RET) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "p" + V "i" ;;
     ASSERT (V "p$b" <=? V "p" + V "i" &&? V "p" + V "i" + 1 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "r" ::= BV.xor 32 (V "r") (V "c") ;;
    (("$a" ::= G "g_poly" + 4 * BV.band 32 (V "r") 15 ;;
      ASSERT (G "g_poly$b" <=? G "g_poly" + 4 * BV.band 32 (V "r") 15 &&? G "g_poly" + 4 * BV.band 32 (V "r") 15 + 4 <=? G "g_poly$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "r" ::= BV.xor 32 (V "t") (BV.lshr 32 (V "r") 4)) ;;
    (("$a" ::= G "g_poly" + 4 * BV.band 32 (V "r") 15 ;;
      ASSERT (G "g_poly$b" <=? G "g_poly" + 4 * BV.band 32 (V "r") 15 &&? G "g_poly" + 4 * BV.band 32 (V "r") 15 + 4 <=? G "g_poly$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "r" ::= BV.xor 32 (V "t") (BV.lshr 32 (V "r") 4)) ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  G "ret_sum_poly" ::= BV.xor 32 (V "r") 4294967295 ;;
  RET

def load_u16Body : Cmd :=
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "b0" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "p" + 1 ;;
   ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
   "b1" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_load_u16" ::= BV.bor 32 (V "b0") (BV.shl 32 (V "b1") 8) ;;
  RET

def get_u32Body : Cmd :=
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "b0" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "p" + 1 ;;
   ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
   "b1" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "p" + 2 ;;
   ASSERT (V "p$b" <=? V "p" + 2 &&? V "p" + 2 + 1 <=? V "p$e") ;;
   "b2" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "p" + 3 ;;
   ASSERT (V "p$b" <=? V "p" + 3 &&? V "p" + 3 + 1 <=? V "p$e") ;;
   "b3" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_get_u32" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (V "b0") (BV.shl 32 (V "b1") 8)) (BV.shl 32 (V "b2") 16)) (BV.shl 32 (V "b3") 24) ;;
  RET

def unpack_headedBody : Cmd :=
  ("sp" ::= V "src" + 0 ;;
   "sp$b" ::= V "src$b" ;;
   "sp$e" ::= V "src$e") ;;
  ("dp" ::= V "dst" + 0 ;;
   "dp$b" ::= V "dst$b" ;;
   "dp$e" ::= V "dst$e") ;;
  WHEN (V "src_len" <? 18) (
    G "ret_unpack_headed" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "sp" + 0 ;;
   ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "c" !=? 31) (
    G "ret_unpack_headed" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "sp" + 1 ;;
   ASSERT (V "sp$b" <=? V "sp" + 1 &&? V "sp" + 1 + 1 <=? V "sp$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "c" !=? 139) (
    G "ret_unpack_headed" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "sp" + 2 ;;
   ASSERT (V "sp$b" <=? V "sp" + 2 &&? V "sp" + 2 + 1 <=? V "sp$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "c" !=? 8) (
    G "ret_unpack_headed" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "sp" + 3 ;;
   ASSERT (V "sp$b" <=? V "sp" + 3 &&? V "sp" + 3 + 1 <=? V "sp$e") ;;
   "fl" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 32 (V "fl") 224 !=? 0) (
    G "ret_unpack_headed" ::= -3 ;;
    RET) ;;
  ("at" ::= V "sp" + 10 ;;
   "at$b" ::= V "sp$b" ;;
   "at$e" ::= V "sp$e") ;;
  WHEN (BV.band 32 (V "fl") 4 !=? 0) (
    CALL "load_u16" [V "at" + 0, V "at$b", V "at$e"] ;;
    "xl" ::= G "ret_load_u16" ;;
    WHEN (BV.sub 32 (V "src_len") 12 <? V "xl") (
      G "ret_unpack_headed" ::= -3 ;;
      RET) ;;
    "at" ::= V "at" + BV.add 32 (V "xl") 2 ;;
    "at$b" ::= V "at$b" ;;
    "at$e" ::= V "at$e") ;;
  WHEN (BV.band 32 (V "fl") 8 !=? 0) (
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1) (
      WHEN (V "src_len" <=? V "at" - V "sp") (
        G "ret_unpack_headed" ::= -3 ;;
        RET) ;;
      ("$a" ::= V "at" + 0 ;;
       ASSERT (V "at$b" <=? V "at" + 0 &&? V "at" + 0 + 1 <=? V "at$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("at" ::= V "at" + 1 ;;
       "at$b" ::= V "at$b" ;;
       "at$e" ::= V "at$e") ;;
      WHEN (V "c" ==? 0) ("go" ::= 0))) ;;
  WHEN (BV.band 32 (V "fl") 16 !=? 0) (
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1) (
      WHEN (V "src_len" <=? V "at" - V "sp") (
        G "ret_unpack_headed" ::= -3 ;;
        RET) ;;
      ("$a" ::= V "at" + 0 ;;
       ASSERT (V "at$b" <=? V "at" + 0 &&? V "at" + 0 + 1 <=? V "at$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("at" ::= V "at" + 1 ;;
       "at$b" ::= V "at$b" ;;
       "at$e" ::= V "at$e") ;;
      WHEN (V "c" ==? 0) ("go" ::= 0))) ;;
  WHEN (BV.band 32 (V "fl") 2 !=? 0) (
    WHEN (BV.sub 32 (V "src_len") 2 <? V "at" - V "sp") (
      G "ret_unpack_headed" ::= -3 ;;
      RET) ;;
    CALL "load_u16" [V "at" + 0, V "at$b", V "at$e"] ;;
    "hc" ::= G "ret_load_u16" ;;
    CALL "sum_poly" [V "sp" + 0, V "sp$b", V "sp$e", BV.cast 32 (V "at" - V "sp")] ;;
    WHEN (V "hc" !=? BV.band 32 (G "ret_sum_poly") 65535) (
      G "ret_unpack_headed" ::= -3 ;;
      RET) ;;
    "at" ::= V "at" + 2 ;;
    "at$b" ::= V "at$b" ;;
    "at$e" ::= V "at$e") ;;
  CALL "get_u32" [V "sp" + BV.sub 32 (V "src_len") 4, V "sp$b", V "sp$e"] ;;
  "cnt" ::= G "ret_get_u32" ;;
  ("$a" ::= V "dst_len" + 0 ;;
   ASSERT (V "dst_len$b" <=? V "dst_len" + 0 &&? V "dst_len" + 0 + 4 <=? V "dst_len$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "k" <? V "cnt") (
    G "ret_unpack_headed" ::= -5 ;;
    RET) ;;
  CALL "get_u32" [V "sp" + BV.sub 32 (V "src_len") 8, V "sp$b", V "sp$e"] ;;
  "sum" ::= G "ret_get_u32" ;;
  WHEN (V "sp" + V "src_len" - V "at" <? 8) (
    G "ret_unpack_headed" ::= -3 ;;
    RET) ;;
  CALL "unpack" [V "dp" + 0, V "dp$b", V "dp$e", V "dst_len" + 0, V "dst_len$b", V "dst_len$e", V "at" + 0, V "at$b", V "at$e", BV.cast 32 (V "sp" + V "src_len" - V "at" - 8)] ;;
  "r" ::= G "ret_unpack" ;;
  WHEN (V "r" !=? 0) (
    G "ret_unpack_headed" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "dst_len" + 0 ;;
   ASSERT (V "dst_len$b" <=? V "dst_len" + 0 &&? V "dst_len" + 0 + 4 <=? V "dst_len$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "k" !=? V "cnt") (
    G "ret_unpack_headed" ::= -3 ;;
    RET) ;;
  CALL "sum_poly" [V "dp" + 0, V "dp$b", V "dp$e", V "cnt"] ;;
  WHEN (V "sum" !=? G "ret_sum_poly") (
    G "ret_unpack_headed" ::= -3 ;;
    RET) ;;
  G "ret_unpack_headed" ::= 0 ;;
  RET

/-- A stream with a variable header: the stream of the library code between a
header of at least 10 bytes and an 8-byte trailer (the second checksum of
the library code of the decoded bytes, then their count, 32-bit
little-endian each). `unpack_headed(dst, dst_len, src, src_len)` needs at
least 18 bytes, checks the first three (`0x1F 0x8B 8`) and the reserved bits
of the flag byte `src[3]` (`0xE0`), then skips, after the first 10 bytes, an
extra field (flag 4: a 16-bit length, then that many bytes), a
zero-terminated name (flag 8) and comment (flag 16), and checks a 16-bit
header check (flag 2: the low half of the second checksum of the header so
far). The decoded count must fit in `*dst_len`, and both trailer fields must
match. The harness: the first input byte is the output size `cap`, the rest
the stream; an output buffer of `cap` bytes and a 32-bit cell holding `cap`.
An empty input calls nothing (`h_short := 1`). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_get_u16" : GVar), ("ret_make_code" : GVar), ("ret_take_bits" : GVar), ("ret_need_bits" : GVar), ("ret_bits_plus" : GVar), ("ret_next_sym" : GVar), ("g_order" : GVar), ("g_order$b" : GVar), ("g_order$e" : GVar), ("g_len_extra" : GVar), ("g_len_extra$b" : GVar), ("g_len_extra$e" : GVar), ("g_len_base" : GVar), ("g_len_base$b" : GVar), ("g_len_base$e" : GVar), ("g_far_extra" : GVar), ("g_far_extra$b" : GVar), ("g_far_extra$e" : GVar), ("g_far_base" : GVar), ("g_far_base$b" : GVar), ("g_far_base$e" : GVar), ("ret_read_codes" : GVar), ("ret_expand_block" : GVar), ("ret_copy_block" : GVar), ("ret_static_block" : GVar), ("ret_coded_block" : GVar), ("ret_unpack" : GVar), ("ret_sum_poly" : GVar), ("ret_load_u16" : GVar), ("ret_get_u32" : GVar), ("ret_unpack_headed" : GVar), ("h_short" : GVar), ("h_cap" : GVar), ("h_r" : GVar), ("g_poly" : GVar), ("g_poly$b" : GVar), ("g_poly$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_len" : GVar), ("h_len$b" : GVar), ("h_len$e" : GVar)]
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
    (("get_u16", proc ["p", "p$b", "p$e"] ["lo", "hi", "$a", "$v"] get_u16Body) : PName × Proc),
    (("set_static_codes", proc ["a", "a$b", "a$e", "b", "b$b", "b$e"] ["i", "q", "q$b", "q$e", "$a", "$v"] set_static_codesBody) : PName × Proc),
    (("make_code", proc ["tr", "tr$b", "tr$e", "ln", "ln$b", "ln$e", "k"] [("q" : Var), ("q$b" : Var), ("q$e" : Var), ("first" : Var), ("first$b" : Var), ("first$e" : Var), ("i" : Var), ("c" : Var), ("x" : Var), ("room" : Var), ("ncodes" : Var), ("used" : Var), ("o" : Var), ("t" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] make_codeBody) : PName × Proc),
    (("fill_bits", proc ["st", "st$b", "st$e", "k"] ["s", "s$b", "s$e", "se", "se$b", "se$e", "s1", "s1$b", "s1$e", "nb", "c", "bb", "$a", "$v"] fill_bitsBody) : PName × Proc),
    (("take_bits", proc ["st", "st$b", "st$e", "k"] ["bb", "r", "nb", "$a", "$v"] take_bitsBody) : PName × Proc),
    (("need_bits", proc ["st", "st$b", "st$e", "k"] ["$a", "$v"] need_bitsBody) : PName × Proc),
    (("bits_plus", proc ["st", "st$b", "st$e", "k", "b"] ["x", "$a", "$v"] bits_plusBody) : PName × Proc),
    (("next_sym", proc ["st", "st$b", "st$e", "tr", "tr$b", "tr$e"] ["q", "q$b", "q$e", "first", "at", "l", "go", "c", "$a", "$v"] next_symBody) : PName × Proc),
    (("read_codes", proc ["st", "st$b", "st$e", "a", "a$b", "a$e", "b", "b$b", "b$e"] [("ln" : Var), ("ln$b" : Var), ("ln$e" : Var), ("lp" : Var), ("lp$b" : Var), ("lp$e" : Var), ("n_lit" : Var), ("n_far" : Var), ("n_len" : Var), ("i" : Var), ("cl" : Var), ("k" : Var), ("r" : Var), ("t" : Var), ("m" : Var), ("s" : Var), ("rep" : Var), ("c" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] read_codesBody) : PName × Proc),
    (("expand_block", proc ["st", "st$b", "st$e", "a", "a$b", "a$e", "b", "b$b", "b$e"] [("p" : Var), ("p$b" : Var), ("p$e" : Var), ("p1" : Var), ("p1$b" : Var), ("p1$e" : Var), ("pe" : Var), ("pe$b" : Var), ("pe$e" : Var), ("p0" : Var), ("p0$b" : Var), ("p0$e" : Var), ("s" : Var), ("sh" : Var), ("t" : Var), ("tb" : Var), ("xb" : Var), ("xv" : Var), ("rep" : Var), ("far" : Var), ("back" : Var), ("i" : Var), ("c" : Var), ("$a" : Var), ("$v" : Var)] expand_blockBody) : PName × Proc),
    (("copy_block", proc ["st", "st$b", "st$e"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("s1" : Var), ("s1$b" : Var), ("s1$e" : Var), ("se" : Var), ("se$b" : Var), ("se$e" : Var), ("p" : Var), ("p$b" : Var), ("p$e" : Var), ("p1" : Var), ("p1$b" : Var), ("p1$e" : Var), ("pe" : Var), ("pe$b" : Var), ("pe$e" : Var), ("n" : Var), ("inv" : Var), ("c" : Var), ("$a" : Var), ("$v" : Var)] copy_blockBody) : PName × Proc),
    (("static_block", proc ["st", "st$b", "st$e"] ["$a", "$v"] static_blockBody) : PName × Proc),
    (("coded_block", proc ["st", "st$b", "st$e"] ["r", "$a", "$v"] coded_blockBody) : PName × Proc),
    (("unpack", proc ["dst", "dst$b", "dst$e", "dst_len", "dst_len$b", "dst_len$e", "src", "src$b", "src$e", "src_len"] [("st" : Var), ("st$b" : Var), ("st$e" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("se" : Var), ("se$b" : Var), ("se$e" : Var), ("p" : Var), ("p$b" : Var), ("p$e" : Var), ("pe" : Var), ("pe$b" : Var), ("pe$e" : Var), ("p0" : Var), ("p0$b" : Var), ("p0$e" : Var), ("final" : Var), ("kind" : Var), ("r" : Var), ("n" : Var), ("sh" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] unpackBody) : PName × Proc),
    (("sum_poly", proc ["p", "p$b", "p$e", "k"] ["r", "i", "c", "t", "$a", "$v"] sum_polyBody) : PName × Proc),
    (("load_u16", proc ["p", "p$b", "p$e"] ["b0", "b1", "$a", "$v"] load_u16Body) : PName × Proc),
    (("get_u32", proc ["p", "p$b", "p$e"] ["b0", "b1", "b2", "b3", "$a", "$v"] get_u32Body) : PName × Proc),
    (("unpack_headed", proc ["dst", "dst$b", "dst$e", "dst_len", "dst_len$b", "dst_len$e", "src", "src$b", "src$e", "src_len"] [("sp" : Var), ("sp$b" : Var), ("sp$e" : Var), ("dp" : Var), ("dp$b" : Var), ("dp$e" : Var), ("at" : Var), ("at$b" : Var), ("at$e" : Var), ("c" : Var), ("fl" : Var), ("xl" : Var), ("go" : Var), ("hc" : Var), ("cnt" : Var), ("sum" : Var), ("r" : Var), ("k" : Var), ("$a" : Var), ("$v" : Var)] unpack_headedBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `32768` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 32768 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T514
