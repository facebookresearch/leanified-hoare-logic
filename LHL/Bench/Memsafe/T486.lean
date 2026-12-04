/-
  memsafe benchmark `memsafe_486`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T486Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T486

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
   (CALL "galloc" [80] ;;
    (G "g_names" ::= G "ret_galloc" + 0 ;;
     G "g_names$b" ::= G "ret_galloc$b" ;;
     G "g_names$e" ::= G "ret_galloc$e") ;;
    (CALL "galloc" [4] ;;
     (G "g_nm0" ::= G "ret_galloc" + 0 ;;
      G "g_nm0$b" ::= G "ret_galloc$b" ;;
      G "g_nm0$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 112 ;;
      "$a" ::= G "g_nm0" + 0 ;;
      ASSERT (G "g_nm0$b" <=? G "g_nm0" + 0 &&? G "g_nm0" + 0 + 1 <=? G "g_nm0$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 114 ;;
      "$a" ::= G "g_nm0" + 1 ;;
      ASSERT (G "g_nm0$b" <=? G "g_nm0" + 1 &&? G "g_nm0" + 1 + 1 <=? G "g_nm0$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "g_nm0" + 2 ;;
      ASSERT (G "g_nm0$b" <=? G "g_nm0" + 2 &&? G "g_nm0" + 2 + 1 <=? G "g_nm0$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    (CALL "galloc" [7] ;;
     (G "g_nm1" ::= G "ret_galloc" + 0 ;;
      G "g_nm1$b" ::= G "ret_galloc$b" ;;
      G "g_nm1$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 115 ;;
      "$a" ::= G "g_nm1" + 0 ;;
      ASSERT (G "g_nm1$b" <=? G "g_nm1" + 0 &&? G "g_nm1" + 0 + 1 <=? G "g_nm1$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 99 ;;
      "$a" ::= G "g_nm1" + 1 ;;
      ASSERT (G "g_nm1$b" <=? G "g_nm1" + 1 &&? G "g_nm1" + 1 + 1 <=? G "g_nm1$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 114 ;;
      "$a" ::= G "g_nm1" + 2 ;;
      ASSERT (G "g_nm1$b" <=? G "g_nm1" + 2 &&? G "g_nm1" + 2 + 1 <=? G "g_nm1$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 105 ;;
      "$a" ::= G "g_nm1" + 3 ;;
      ASSERT (G "g_nm1$b" <=? G "g_nm1" + 3 &&? G "g_nm1" + 3 + 1 <=? G "g_nm1$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 112 ;;
      "$a" ::= G "g_nm1" + 4 ;;
      ASSERT (G "g_nm1$b" <=? G "g_nm1" + 4 &&? G "g_nm1" + 4 + 1 <=? G "g_nm1$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "g_nm1" + 5 ;;
      ASSERT (G "g_nm1$b" <=? G "g_nm1" + 5 &&? G "g_nm1" + 5 + 1 <=? G "g_nm1$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    (CALL "galloc" [6] ;;
     (G "g_nm2" ::= G "ret_galloc" + 0 ;;
      G "g_nm2$b" ::= G "ret_galloc$b" ;;
      G "g_nm2$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 115 ;;
      "$a" ::= G "g_nm2" + 0 ;;
      ASSERT (G "g_nm2$b" <=? G "g_nm2" + 0 &&? G "g_nm2" + 0 + 1 <=? G "g_nm2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "g_nm2" + 1 ;;
      ASSERT (G "g_nm2$b" <=? G "g_nm2" + 1 &&? G "g_nm2" + 1 + 1 <=? G "g_nm2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 121 ;;
      "$a" ::= G "g_nm2" + 2 ;;
      ASSERT (G "g_nm2$b" <=? G "g_nm2" + 2 &&? G "g_nm2" + 2 + 1 <=? G "g_nm2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 108 ;;
      "$a" ::= G "g_nm2" + 3 ;;
      ASSERT (G "g_nm2$b" <=? G "g_nm2" + 3 &&? G "g_nm2" + 3 + 1 <=? G "g_nm2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "g_nm2" + 4 ;;
      ASSERT (G "g_nm2$b" <=? G "g_nm2" + 4 &&? G "g_nm2" + 4 + 1 <=? G "g_nm2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    (CALL "galloc" [9] ;;
     (G "g_nm3" ::= G "ret_galloc" + 0 ;;
      G "g_nm3$b" ::= G "ret_galloc$b" ;;
      G "g_nm3$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "g_nm3" + 0 ;;
      ASSERT (G "g_nm3$b" <=? G "g_nm3" + 0 &&? G "g_nm3" + 0 + 1 <=? G "g_nm3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "g_nm3" + 1 ;;
      ASSERT (G "g_nm3$b" <=? G "g_nm3" + 1 &&? G "g_nm3" + 1 + 1 <=? G "g_nm3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 120 ;;
      "$a" ::= G "g_nm3" + 2 ;;
      ASSERT (G "g_nm3$b" <=? G "g_nm3" + 2 &&? G "g_nm3" + 2 + 1 <=? G "g_nm3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "g_nm3" + 3 ;;
      ASSERT (G "g_nm3$b" <=? G "g_nm3" + 3 &&? G "g_nm3" + 3 + 1 <=? G "g_nm3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 97 ;;
      "$a" ::= G "g_nm3" + 4 ;;
      ASSERT (G "g_nm3$b" <=? G "g_nm3" + 4 &&? G "g_nm3" + 4 + 1 <=? G "g_nm3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 114 ;;
      "$a" ::= G "g_nm3" + 5 ;;
      ASSERT (G "g_nm3$b" <=? G "g_nm3" + 5 &&? G "g_nm3" + 5 + 1 <=? G "g_nm3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "g_nm3" + 6 ;;
      ASSERT (G "g_nm3$b" <=? G "g_nm3" + 6 &&? G "g_nm3" + 6 + 1 <=? G "g_nm3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 97 ;;
      "$a" ::= G "g_nm3" + 7 ;;
      ASSERT (G "g_nm3$b" <=? G "g_nm3" + 7 &&? G "g_nm3" + 7 + 1 <=? G "g_nm3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    ("$v" ::= G "g_nm0" ;;
     "$a" ::= G "g_names" + 0 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 0 &&? G "g_names" + 0 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_nm0$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_nm0$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= 3 ;;
     "$a" ::= G "g_names" + 8 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 8 &&? G "g_names" + 8 + 1 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= G "g_nm1" ;;
     "$a" ::= G "g_names" + 16 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 16 &&? G "g_names" + 16 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_nm1$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_nm1$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= 6 ;;
     "$a" ::= G "g_names" + 24 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 24 &&? G "g_names" + 24 + 1 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= G "g_nm2" ;;
     "$a" ::= G "g_names" + 32 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 32 &&? G "g_names" + 32 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_nm2$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_nm2$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= 5 ;;
     "$a" ::= G "g_names" + 40 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 40 &&? G "g_names" + 40 + 1 <=? G "g_names$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= G "g_nm3" ;;
     "$a" ::= G "g_names" + 48 ;;
     ASSERT (G "g_names$b" <=? G "g_names" + 48 &&? G "g_names" + 48 + 8 <=? G "g_names$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "g_nm3$b" ;;
     "mend"⟦V "$a"⟧ ::= G "g_nm3$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= 8 ;;
    "$a" ::= G "g_names" + 56 ;;
    ASSERT (G "g_names$b" <=? G "g_names" + 56 &&? G "g_names" + 56 + 1 <=? G "g_names$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ((CALL "galloc" [4] ;;
     (G "g_lit2" ::= G "ret_galloc" + 0 ;;
      G "g_lit2$b" ::= G "ret_galloc$b" ;;
      G "g_lit2$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 45 ;;
      "$a" ::= G "g_lit2" + 0 ;;
      ASSERT (G "g_lit2$b" <=? G "g_lit2" + 0 &&? G "g_lit2" + 0 + 1 <=? G "g_lit2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 45 ;;
      "$a" ::= G "g_lit2" + 1 ;;
      ASSERT (G "g_lit2$b" <=? G "g_lit2" + 1 &&? G "g_lit2" + 1 + 1 <=? G "g_lit2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 62 ;;
      "$a" ::= G "g_lit2" + 2 ;;
      ASSERT (G "g_lit2$b" <=? G "g_lit2" + 2 &&? G "g_lit2" + 2 + 1 <=? G "g_lit2$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    (CALL "galloc" [3] ;;
     (G "g_lit3" ::= G "ret_galloc" + 0 ;;
      G "g_lit3$b" ::= G "ret_galloc$b" ;;
      G "g_lit3$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 63 ;;
      "$a" ::= G "g_lit3" + 0 ;;
      ASSERT (G "g_lit3$b" <=? G "g_lit3" + 0 &&? G "g_lit3" + 0 + 1 <=? G "g_lit3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 62 ;;
      "$a" ::= G "g_lit3" + 1 ;;
      ASSERT (G "g_lit3$b" <=? G "g_lit3" + 1 &&? G "g_lit3" + 1 + 1 <=? G "g_lit3$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    (CALL "galloc" [2] ;;
     (G "g_lit4" ::= G "ret_galloc" + 0 ;;
      G "g_lit4$b" ::= G "ret_galloc$b" ;;
      G "g_lit4$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 62 ;;
      "$a" ::= G "g_lit4" + 0 ;;
      ASSERT (G "g_lit4$b" <=? G "g_lit4" + 0 &&? G "g_lit4" + 0 + 1 <=? G "g_lit4$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "galloc" [4] ;;
    (G "g_lit5" ::= G "ret_galloc" + 0 ;;
     G "g_lit5$b" ::= G "ret_galloc$b" ;;
     G "g_lit5$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 93 ;;
     "$a" ::= G "g_lit5" + 0 ;;
     ASSERT (G "g_lit5$b" <=? G "g_lit5" + 0 &&? G "g_lit5" + 0 + 1 <=? G "g_lit5$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 93 ;;
     "$a" ::= G "g_lit5" + 1 ;;
     ASSERT (G "g_lit5$b" <=? G "g_lit5" + 1 &&? G "g_lit5" + 1 + 1 <=? G "g_lit5$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 62 ;;
     "$a" ::= G "g_lit5" + 2 ;;
     ASSERT (G "g_lit5$b" <=? G "g_lit5" + 2 &&? G "g_lit5" + 2 + 1 <=? G "g_lit5$e") ;;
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
   IF (G "$n" >? 0) (
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= 1 + G "h_c" % 7 ;;
     "$a" ::= G "h_cx" + 568 ;;
     ASSERT (G "h_cx$b" <=? G "h_cx" + 568 &&? G "h_cx" + 568 + 4 <=? G "h_cx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) (
     "$v" ::= 6 ;;
     "$a" ::= G "h_cx" + 568 ;;
     ASSERT (G "h_cx$b" <=? G "h_cx" + 568 &&? G "h_cx" + 568 + 4 <=? G "h_cx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   G "h_off" ::= 0 ;;
   WHILE (G "h_off" <? G "$n") (
     (("$v" ::= 0 ;;
       "$a" ::= G "h_stop" + 0 ;;
       ASSERT (G "h_stop$b" <=? G "h_stop" + 0 &&? G "h_stop" + 0 + 4 <=? G "h_stop$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      CALL "raw_stop" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_off", G "h_stop" + 0, G "h_stop$b", G "h_stop$e"] ;;
      G "h_r" ::= G "ret_raw_stop" ;;
      G "h_count" ::= BV.add 32 (G "h_count") 1 ;;
      G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_r")) ;;
      ("$a" ::= G "h_stop" + 0 ;;
       ASSERT (G "h_stop$b" <=? G "h_stop" + 0 &&? G "h_stop" + 0 + 4 <=? G "h_stop$e") ;;
       G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_e"))) ;;
     CALL "row_end" [G "h_off"] ;;
     G "h_off" ::= G "ret_row_end" + 1)) ;;
  G "stk_top" ::= V "$sp"

def raw_stopBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$a" ::= V "cx" + 568 ;;
   ASSERT (V "cx$b" <=? V "cx" + 568 &&? V "cx" + 568 + 4 <=? V "cx$e") ;;
   "kind" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (V "kind" ==? 1) (
    "o" ::= V "first" ;;
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1) (
      IF (BV.add 32 (V "o") 1 <? V "tsz") (
        ("$a" ::= V "txt" + V "o" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "a" ==? 13 ||? V "a" ==? 10) (
          "go" ::= 0) (
          ("$a" ::= V "txt" + V "o" ;;
           ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "a" ==? 60) (
            ("$a" ::= V "txt" + BV.add 32 (V "o") 1 ;;
             ASSERT (V "txt$b" <=? V "txt" + BV.add 32 (V "o") 1 &&? V "txt" + BV.add 32 (V "o") 1 + 1 <=? V "txt$e") ;;
             "b" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "b" ==? 47) (
              "i" ::= 0 ;;
              ("$a" ::= G "g_names" + 16 * V "i" ;;
               ASSERT (G "g_names$b" <=? G "g_names" + 16 * V "i" &&? G "g_names" + 16 * V "i" + 8 <=? G "g_names$e") ;;
               "nm" ::= A "mem" (V "$a") ;;
               "nm$b" ::= A "mbase" (V "$a") ;;
               "nm$e" ::= A "mend" (V "$a")) ;;
              WHILE (V "nm" !=? 0) (
                ("$a" ::= G "g_names" + (16 * V "i" + 8) ;;
                 ASSERT (G "g_names$b" <=? G "g_names" + (16 * V "i" + 8) &&? G "g_names" + (16 * V "i" + 8) + 1 <=? G "g_names$e") ;;
                 "k" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (BV.add 32 (BV.add 32 (V "o") 2) (V "k") <? V "tsz") (
                  ("$a" ::= G "g_names" + 16 * V "i" ;;
                   ASSERT (G "g_names$b" <=? G "g_names" + 16 * V "i" &&? G "g_names" + 16 * V "i" + 8 <=? G "g_names$e") ;;
                   "nm" ::= A "mem" (V "$a") ;;
                   "nm$b" ::= A "mbase" (V "$a") ;;
                   "nm$e" ::= A "mend" (V "$a")) ;;
                  ("$a" ::= G "g_names" + (16 * V "i" + 8) ;;
                   ASSERT (G "g_names$b" <=? G "g_names" + (16 * V "i" + 8) &&? G "g_names" + (16 * V "i" + 8) + 1 <=? G "g_names$e") ;;
                   "k" ::= A "mem" (V "$a") + 256 * 0) ;;
                  CALL "same_nocase" [V "txt" + BV.add 32 (V "o") 2, V "txt$b", V "txt$e", V "nm" + 0, V "nm$b", V "nm$e", V "k"] ;;
                  WHEN (G "ret_same_nocase" !=? 0) (
                    ("$a" ::= G "g_names" + (16 * V "i" + 8) ;;
                     ASSERT (G "g_names$b" <=? G "g_names" + (16 * V "i" + 8) &&? G "g_names" + (16 * V "i" + 8) + 1 <=? G "g_names$e") ;;
                     "k" ::= A "mem" (V "$a") + 256 * 0) ;;
                    ("$a" ::= V "txt" + BV.add 32 (BV.add 32 (V "o") 2) (V "k") ;;
                     ASSERT (V "txt$b" <=? V "txt" + BV.add 32 (BV.add 32 (V "o") 2) (V "k") &&? V "txt" + BV.add 32 (BV.add 32 (V "o") 2) (V "k") + 1 <=? V "txt$e") ;;
                     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
                    WHEN (V "a" ==? 62) (
                      ("$a" ::= G "g_names" + (16 * V "i" + 8) ;;
                       ASSERT (G "g_names$b" <=? G "g_names" + (16 * V "i" + 8) &&? G "g_names" + (16 * V "i" + 8) + 1 <=? G "g_names$e") ;;
                       "k" ::= A "mem" (V "$a") + 256 * 0) ;;
                      ("$v" ::= BV.add 32 (BV.add 32 (BV.add 32 (V "o") 2) (V "k")) 1 ;;
                       "$a" ::= V "p_stop" + 0 ;;
                       ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                       SKIP) ;;
                      G "ret_raw_stop" ::= 1 ;;
                      RET))) ;;
                "i" ::= V "i" + 1 ;;
                "$a" ::= G "g_names" + 16 * V "i" ;;
                ASSERT (G "g_names$b" <=? G "g_names" + 16 * V "i" &&? G "g_names" + 16 * V "i" + 8 <=? G "g_names$e") ;;
                "nm" ::= A "mem" (V "$a") ;;
                "nm$b" ::= A "mbase" (V "$a") ;;
                "nm$e" ::= A "mend" (V "$a")))) ;;
          "o" ::= BV.add 32 (V "o") 1)) (
        "go" ::= 0)) ;;
    ("$v" ::= V "o" ;;
     "$a" ::= V "p_stop" + 0 ;;
     ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_raw_stop" ::= 0 ;;
    RET) (
    IF (V "kind" ==? 2) (
      CALL "row_has" [V "cx" + 0, V "cx$b", V "cx$e", V "first", G "g_lit2" + 0, G "g_lit2$b", G "g_lit2$e", 3, V "p_stop" + 0, V "p_stop$b", V "p_stop$e"] ;;
      IF (G "ret_row_has" !=? 0) (
        G "ret_raw_stop" ::= 2 ;;
        RET) (
        G "ret_raw_stop" ::= 0 ;;
        RET)) (
      IF (V "kind" ==? 3) (
        CALL "row_has" [V "cx" + 0, V "cx$b", V "cx$e", V "first", G "g_lit3" + 0, G "g_lit3$b", G "g_lit3$e", 2, V "p_stop" + 0, V "p_stop$b", V "p_stop$e"] ;;
        IF (G "ret_row_has" !=? 0) (
          G "ret_raw_stop" ::= 3 ;;
          RET) (
          G "ret_raw_stop" ::= 0 ;;
          RET)) (
        IF (V "kind" ==? 4) (
          CALL "row_has" [V "cx" + 0, V "cx$b", V "cx$e", V "first", G "g_lit4" + 0, G "g_lit4$b", G "g_lit4$e", 1, V "p_stop" + 0, V "p_stop$b", V "p_stop$e"] ;;
          IF (G "ret_row_has" !=? 0) (
            G "ret_raw_stop" ::= 4 ;;
            RET) (
            G "ret_raw_stop" ::= 0 ;;
            RET)) (
          IF (V "kind" ==? 5) (
            CALL "row_has" [V "cx" + 0, V "cx$b", V "cx$e", V "first", G "g_lit5" + 0, G "g_lit5$b", G "g_lit5$e", 3, V "p_stop" + 0, V "p_stop$b", V "p_stop$e"] ;;
            IF (G "ret_row_has" !=? 0) (
              G "ret_raw_stop" ::= 5 ;;
              RET) (
              G "ret_raw_stop" ::= 0 ;;
              RET)) (
            IF (V "kind" ==? 6 ||? V "kind" ==? 7) (
              "b" ::= 0 ;;
              IF (V "tsz" <=? V "first") (
                "b" ::= 1) (
                ("$a" ::= V "txt" + V "first" ;;
                 ASSERT (V "txt$b" <=? V "txt" + V "first" &&? V "txt" + V "first" + 1 <=? V "txt$e") ;;
                 "a" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "a" ==? 13 ||? V "a" ==? 10) ("b" ::= 1)) ;;
              WHEN (V "b" ==? 1) (
                ("$v" ::= V "first" ;;
                 "$a" ::= V "p_stop" + 0 ;;
                 ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                 "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                 SKIP) ;;
                ("$a" ::= V "cx" + 568 ;;
                 ASSERT (V "cx$b" <=? V "cx" + 568 &&? V "cx" + 568 + 4 <=? V "cx$e") ;;
                 "kind" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                G "ret_raw_stop" ::= V "kind" ;;
                RET) ;;
              G "ret_raw_stop" ::= 0 ;;
              RET) (
              STOP))))))

def row_hasBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "i" ::= V "first" ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? BV.add 32 (V "i") (V "k") <? V "tsz") (
    ("$a" ::= V "txt" + V "i" ;;
     ASSERT (V "txt$b" <=? V "txt" + V "i" &&? V "txt" + V "i" + 1 <=? V "txt$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "a" ==? 13 ||? V "a" ==? 10) (
      "go" ::= 0) (
      CALL "memcmp" [V "txt" + V "i", V "txt$b", V "txt$e", V "what" + 0, V "what$b", V "what$e", V "k"] ;;
      WHEN (G "ret_memcmp" ==? 0) (
        ("$v" ::= BV.add 32 (V "i") (V "k") ;;
         "$a" ::= V "p_stop" + 0 ;;
         ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        G "ret_row_has" ::= 1 ;;
        RET) ;;
      "i" ::= BV.add 32 (V "i") 1)) ;;
  ("$v" ::= V "i" ;;
   "$a" ::= V "p_stop" + 0 ;;
   ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_row_has" ::= 0 ;;
  RET

def same_nocaseBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "s1" + V "i" ;;
     ASSERT (V "s1$b" <=? V "s1" + V "i" &&? V "s1" + V "i" + 1 <=? V "s1$e") ;;
     "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "s2" + V "i" ;;
     ASSERT (V "s2$b" <=? V "s2" + V "i" &&? V "s2" + V "i" + 1 <=? V "s2$e") ;;
     "c2" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c1" >=? 97 &&? V "c1" <=? 122) ("c1" ::= V "c1" - 32) ;;
    WHEN (V "c2" >=? 97 &&? V "c2" <=? 122) ("c2" ::= V "c2" - 32) ;;
    WHEN (V "c1" !=? V "c2") (
      G "ret_same_nocase" ::= 0 ;;
      RET) ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  G "ret_same_nocase" ::= 1 ;;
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

/-- The end test of a raw block, by the block's kind (the state's `CX_KIND`
field, 1 to 7): kind 1 ends on a line holding `</` followed by one of four
names (any letter case) and `>`; kinds 2 to 5 end on a line holding `-->`,
`?>`, `>` or `]]>`; kinds 6 and 7 end on an empty position (the end of the
text or a line break). `p_stop` receives where the scan ended, on failure
too. The four names sit in a global table of `{ char *name; uint8 len; }`
entries (16 bytes each, the length at offset 8) ended by a NULL name. The
harness sets the kind to `1 + in[0] % 7` (6 for an empty text) and calls the
test at every line start. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_hash" : GVar), ("h_count" : GVar), ("h_off" : GVar), ("h_e" : GVar), ("h_c" : GVar), ("h_r" : GVar), ("ret_row_end" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("h_cx" : GVar), ("h_cx$b" : GVar), ("h_cx$e" : GVar), ("ret_raw_stop" : GVar), ("ret_row_has" : GVar), ("ret_same_nocase" : GVar), ("g_names" : GVar), ("g_names$b" : GVar), ("g_names$e" : GVar), ("g_nm0" : GVar), ("g_nm0$b" : GVar), ("g_nm0$e" : GVar), ("g_nm1" : GVar), ("g_nm1$b" : GVar), ("g_nm1$e" : GVar), ("g_nm2" : GVar), ("g_nm2$b" : GVar), ("g_nm2$e" : GVar), ("g_nm3" : GVar), ("g_nm3$b" : GVar), ("g_nm3$e" : GVar), ("g_lit2" : GVar), ("g_lit2$b" : GVar), ("g_lit2$e" : GVar), ("g_lit3" : GVar), ("g_lit3$b" : GVar), ("g_lit3$e" : GVar), ("g_lit4" : GVar), ("g_lit4$b" : GVar), ("g_lit4$e" : GVar), ("g_lit5" : GVar), ("g_lit5$b" : GVar), ("g_lit5$e" : GVar), ("h_stop" : GVar), ("h_stop$b" : GVar), ("h_stop$e" : GVar)]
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
    (("raw_stop", proc ["cx", "cx$b", "cx$e", "first", "p_stop", "p_stop$b", "p_stop$e"] ["txt", "txt$b", "txt$e", "tsz", "kind", "o", "a", "b", "i", "k", "go", "nm", "nm$b", "nm$e", "$a", "$v"] raw_stopBody) : PName × Proc),
    (("row_has", proc ["cx", "cx$b", "cx$e", "first", "what", "what$b", "what$e", "k", "p_stop", "p_stop$b", "p_stop$e"] ["txt", "txt$b", "txt$e", "tsz", "i", "a", "go", "$a", "$v"] row_hasBody) : PName × Proc),
    (("same_nocase", proc ["s1", "s1$b", "s1$e", "s2", "s2$b", "s2$e", "k"] ["i", "c1", "c2", "$a", "$v"] same_nocaseBody) : PName × Proc),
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

end LHL.Bench.Memsafe.T486
