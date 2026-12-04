/-
  memsafe benchmark `memsafe_3943`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T3943Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T3943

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
  ((CALL "galloc" [17] ;;
    (G "g_dig" ::= G "ret_galloc" + 0 ;;
     G "g_dig$b" ::= G "ret_galloc$b" ;;
     G "g_dig$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 48 ;;
     "$a" ::= G "g_dig" + 0 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 0 &&? G "g_dig" + 0 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 49 ;;
     "$a" ::= G "g_dig" + 1 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 1 &&? G "g_dig" + 1 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 50 ;;
     "$a" ::= G "g_dig" + 2 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 2 &&? G "g_dig" + 2 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 51 ;;
     "$a" ::= G "g_dig" + 3 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 3 &&? G "g_dig" + 3 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 52 ;;
     "$a" ::= G "g_dig" + 4 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 4 &&? G "g_dig" + 4 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 53 ;;
     "$a" ::= G "g_dig" + 5 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 5 &&? G "g_dig" + 5 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 54 ;;
     "$a" ::= G "g_dig" + 6 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 6 &&? G "g_dig" + 6 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 55 ;;
     "$a" ::= G "g_dig" + 7 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 7 &&? G "g_dig" + 7 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 56 ;;
     "$a" ::= G "g_dig" + 8 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 8 &&? G "g_dig" + 8 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 57 ;;
     "$a" ::= G "g_dig" + 9 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 9 &&? G "g_dig" + 9 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 65 ;;
     "$a" ::= G "g_dig" + 10 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 10 &&? G "g_dig" + 10 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 66 ;;
     "$a" ::= G "g_dig" + 11 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 11 &&? G "g_dig" + 11 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 67 ;;
     "$a" ::= G "g_dig" + 12 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 12 &&? G "g_dig" + 12 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 68 ;;
     "$a" ::= G "g_dig" + 13 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 13 &&? G "g_dig" + 13 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 69 ;;
     "$a" ::= G "g_dig" + 14 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 14 &&? G "g_dig" + 14 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 70 ;;
     "$a" ::= G "g_dig" + 15 ;;
     ASSERT (G "g_dig$b" <=? G "g_dig" + 15 &&? G "g_dig" + 15 + 1 <=? G "g_dig$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [10] ;;
   (G "g_par" ::= G "ret_galloc" + 0 ;;
    G "g_par$b" ::= G "ret_galloc$b" ;;
    G "g_par$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_par" + 0 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 0 &&? G "g_par" + 0 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 50 ;;
    "$a" ::= G "g_par" + 1 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 1 &&? G "g_par" + 1 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 51 ;;
    "$a" ::= G "g_par" + 2 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 2 &&? G "g_par" + 2 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 52 ;;
    "$a" ::= G "g_par" + 3 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 3 &&? G "g_par" + 3 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 53 ;;
    "$a" ::= G "g_par" + 4 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 4 &&? G "g_par" + 4 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 54 ;;
    "$a" ::= G "g_par" + 5 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 5 &&? G "g_par" + 5 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 55 ;;
    "$a" ::= G "g_par" + 6 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 6 &&? G "g_par" + 6 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 56 ;;
    "$a" ::= G "g_par" + 7 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 7 &&? G "g_par" + 7 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 57 ;;
    "$a" ::= G "g_par" + 8 ;;
    ASSERT (G "g_par$b" <=? G "g_par" + 8 &&? G "g_par" + 8 + 1 <=? G "g_par$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  (CALL "galloc" [35] ;;
   (G "g_tpl" ::= G "ret_galloc" + 0 ;;
    G "g_tpl$b" ::= G "ret_galloc$b" ;;
    G "g_tpl$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 107 ;;
    "$a" ::= G "g_tpl" + 0 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 0 &&? G "g_tpl" + 0 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 101 ;;
    "$a" ::= G "g_tpl" + 1 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 1 &&? G "g_tpl" + 1 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 121 ;;
    "$a" ::= G "g_tpl" + 2 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 2 &&? G "g_tpl" + 2 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 119 ;;
    "$a" ::= G "g_tpl" + 3 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 3 &&? G "g_tpl" + 3 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 111 ;;
    "$a" ::= G "g_tpl" + 4 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 4 &&? G "g_tpl" + 4 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 114 ;;
    "$a" ::= G "g_tpl" + 5 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 5 &&? G "g_tpl" + 5 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 100 ;;
    "$a" ::= G "g_tpl" + 6 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 6 &&? G "g_tpl" + 6 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 32 ;;
    "$a" ::= G "g_tpl" + 7 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 7 &&? G "g_tpl" + 7 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 34 ;;
    "$a" ::= G "g_tpl" + 8 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 8 &&? G "g_tpl" + 8 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 64 ;;
    "$a" ::= G "g_tpl" + 9 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 9 &&? G "g_tpl" + 9 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_tpl" + 10 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 10 &&? G "g_tpl" + 10 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 34 ;;
    "$a" ::= G "g_tpl" + 11 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 11 &&? G "g_tpl" + 11 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 58 ;;
    "$a" ::= G "g_tpl" + 12 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 12 &&? G "g_tpl" + 12 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 32 ;;
    "$a" ::= G "g_tpl" + 13 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 13 &&? G "g_tpl" + 13 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 98 ;;
    "$a" ::= G "g_tpl" + 14 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 14 &&? G "g_tpl" + 14 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_tpl" + 15 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 15 &&? G "g_tpl" + 15 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 100 ;;
    "$a" ::= G "g_tpl" + 16 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 16 &&? G "g_tpl" + 16 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 32 ;;
    "$a" ::= G "g_tpl" + 17 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 17 &&? G "g_tpl" + 17 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 99 ;;
    "$a" ::= G "g_tpl" + 18 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 18 &&? G "g_tpl" + 18 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 104 ;;
    "$a" ::= G "g_tpl" + 19 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 19 &&? G "g_tpl" + 19 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_tpl" + 20 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 20 &&? G "g_tpl" + 20 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 114 ;;
    "$a" ::= G "g_tpl" + 21 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 21 &&? G "g_tpl" + 21 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_tpl" + 22 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 22 &&? G "g_tpl" + 22 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 99 ;;
    "$a" ::= G "g_tpl" + 23 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 23 &&? G "g_tpl" + 23 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 116 ;;
    "$a" ::= G "g_tpl" + 24 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 24 &&? G "g_tpl" + 24 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 101 ;;
    "$a" ::= G "g_tpl" + 25 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 25 &&? G "g_tpl" + 25 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 114 ;;
    "$a" ::= G "g_tpl" + 26 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 26 &&? G "g_tpl" + 26 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 32 ;;
    "$a" ::= G "g_tpl" + 27 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 27 &&? G "g_tpl" + 27 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 39 ;;
    "$a" ::= G "g_tpl" + 28 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 28 &&? G "g_tpl" + 28 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_tpl" + 29 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 29 &&? G "g_tpl" + 29 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 120 ;;
    "$a" ::= G "g_tpl" + 30 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 30 &&? G "g_tpl" + 30 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 64 ;;
    "$a" ::= G "g_tpl" + 31 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 31 &&? G "g_tpl" + 31 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 50 ;;
    "$a" ::= G "g_tpl" + 32 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 32 &&? G "g_tpl" + 32 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 39 ;;
    "$a" ::= G "g_tpl" + 33 ;;
    ASSERT (G "g_tpl$b" <=? G "g_tpl" + 33 &&? G "g_tpl" + 33 + 1 <=? G "g_tpl$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    CALL "mk_ctx" [] ;;
    (G "h_c" ::= G "ret_mk_ctx" + 0 ;;
     G "h_c$b" ::= G "ret_mk_ctx$b" ;;
     G "h_c$e" ::= G "ret_mk_ctx$e") ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? 255) (
      G "h_s" ::= 0 ;;
      G "h_s$b" ::= 0 ;;
      G "h_s$e" ::= 0) (
      CALL "mk_str" [G "$in" + 1, G "$in$b", G "$in$e", G "$n" - 1] ;;
      G "h_s" ::= G "ret_mk_str" + 0 ;;
      G "h_s$b" ::= G "ret_mk_str$b" ;;
      G "h_s$e" ::= G "ret_mk_str$e") ;;
    CALL "mk_stars" [80] ;;
    (G "h_d" ::= G "ret_mk_stars" + 0 ;;
     G "h_d$b" ::= G "ret_mk_stars$b" ;;
     G "h_d$e" ::= G "ret_mk_stars$e") ;;
    IF (G "h_c" ==? 0 ||? V "x" !=? 255 &&? G "h_s" ==? 0 ||? G "h_d" ==? 0) (
      G "h_nomem" ::= 1) (
      CALL "key_clean" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_s" + 0, G "h_s$b", G "h_s$e", G "h_d" + 0, G "h_d$b", G "h_d$e"] ;;
      G "h_r" ::= G "ret_key_clean"))

def key_cleanBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("ok" ::= V "key" + 0 ;;
    "ok$b" ::= V "key$b" ;;
    "ok$e" ::= V "key$e") ;;
   "kl" ::= 0 ;;
   "bad" ::= 0 ;;
   "sp" ::= 1 ;;
   WHEN (V "key" ==? 0) (
     ("$v" ::= 0 ;;
      "$a" ::= V "nk" + 0 ;;
      ASSERT (V "nk$b" <=? V "nk" + 0 &&? V "nk" + 0 + 1 <=? V "nk$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     G "ret_key_clean" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "key" + 0 ;;
    ASSERT (V "key$b" <=? V "key" + 0 &&? V "key" + 0 + 1 <=? V "key$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHILE (V "x" !=? 0 &&? V "kl" <? 79) (
     ("$a" ::= V "key" + 0 ;;
      ASSERT (V "key$b" <=? V "key" + 0 &&? V "key" + 0 + 1 <=? V "key$e") ;;
      "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("key" ::= V "key" + 1 ;;
      "key$b" ::= V "key$b" ;;
      "key$e" ::= V "key$e") ;;
     IF (V "ch" >? 32 &&? V "ch" <=? 126 ||? V "ch" >=? 161) (
       ("$v" ::= V "ch" ;;
        "$a" ::= V "nk" + 0 ;;
        ASSERT (V "nk$b" <=? V "nk" + 0 &&? V "nk" + 0 + 1 <=? V "nk$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("nk" ::= V "nk" + 1 ;;
        "nk$b" ::= V "nk$b" ;;
        "nk$e" ::= V "nk$e") ;;
       "kl" ::= V "kl" + 1 ;;
       "sp" ::= 0) (
       IF (V "sp" ==? 0) (
         ("$v" ::= 32 ;;
          "$a" ::= V "nk" + 0 ;;
          ASSERT (V "nk$b" <=? V "nk" + 0 &&? V "nk" + 0 + 1 <=? V "nk$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("nk" ::= V "nk" + 1 ;;
          "nk$b" ::= V "nk$b" ;;
          "nk$e" ::= V "nk$e") ;;
         "kl" ::= V "kl" + 1 ;;
         "sp" ::= 1 ;;
         WHEN (V "ch" !=? 32) ("bad" ::= V "ch")) (
         WHEN (V "bad" ==? 0) ("bad" ::= V "ch"))) ;;
     "$a" ::= V "key" + 0 ;;
     ASSERT (V "key$b" <=? V "key" + 0 &&? V "key" + 0 + 1 <=? V "key$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "kl" >? 0 &&? V "sp" !=? 0) (
     "kl" ::= V "kl" - 1 ;;
     ("nk" ::= V "nk" + -1 ;;
      "nk$b" ::= V "nk$b" ;;
      "nk$e" ::= V "nk$e") ;;
     WHEN (V "bad" ==? 0) ("bad" ::= 32)) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "nk" + 0 ;;
    ASSERT (V "nk$b" <=? V "nk" + 0 &&? V "nk" + 0 + 1 <=? V "nk$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   WHEN (V "kl" ==? 0) (
     G "ret_key_clean" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "key" + 0 ;;
    ASSERT (V "key$b" <=? V "key" + 0 &&? V "key" + 0 + 1 <=? V "key$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "x" !=? 0) (
     CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0]) (
     WHEN (V "bad" !=? 0) (
       CALL "alloca" [256] ;;
       ("pa" ::= G "ret_alloca" + 0 ;;
        "pa$b" ::= G "ret_alloca$b" ;;
        "pa$e" ::= G "ret_alloca$e") ;;
       CALL "arg_set" [V "pa" + 0, V "pa$b", V "pa$e", 1, V "ok" + 0, V "ok$b", V "ok$e"] ;;
       CALL "arg_mgned" [V "pa" + 0, V "pa$b", V "pa$e", 2, 4, V "bad"] ;;
       CALL "note_fmt" [V "c" + 0, V "c$b", V "c$e", V "pa" + 0, V "pa$b", V "pa$e", G "g_tpl" + 0, G "g_tpl$b", G "g_tpl$e"])) ;;
   G "ret_key_clean" ::= V "kl" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def cat_capBody : Cmd :=
  WHEN (V "b" !=? 0 &&? V "pos" <? V "size") (
    WHEN (V "s" !=? 0) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHILE (V "x" !=? 0 &&? V "pos" <? BV.sub 64 (V "size") 1) (
        ("$a" ::= V "s" + 0 ;;
         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= V "x" ;;
         "$a" ::= V "b" + V "pos" ;;
         ASSERT (V "b$b" <=? V "b" + V "pos" &&? V "b" + V "pos" + 1 <=? V "b$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "pos" ::= V "pos" + 1 ;;
        ("s" ::= V "s" + 1 ;;
         "s$b" ::= V "s$b" ;;
         "s$e" ::= V "s$e") ;;
        "$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0)) ;;
    "$v" ::= 0 ;;
    "$a" ::= V "b" + V "pos" ;;
    ASSERT (V "b$b" <=? V "b" + V "pos" &&? V "b" + V "pos" + 1 <=? V "b$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  G "ret_cat_cap" ::= V "pos" ;;
  RET

def num_strBody : Cmd :=
  "cnt" ::= 0 ;;
  "mc" ::= 1 ;;
  "out" ::= 0 ;;
  ("e" ::= V "e" + -1 ;;
   "e$b" ::= V "e$b" ;;
   "e$e" ::= V "e$e") ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  WHILE (V "st" <? V "e" &&? (V "v" !=? 0 ||? V "cnt" <? V "mc")) (
    IF (V "fmt" ==? 5) (
      "mc" ::= 5 ;;
      WHEN (V "out" !=? 0 ||? BV.urem 64 (V "v") 10 !=? 0) (
        (("e" ::= V "e" + -1 ;;
          "e$b" ::= V "e$b" ;;
          "e$e" ::= V "e$e") ;;
         ("$a" ::= G "g_dig" + BV.urem 64 (V "v") 10 ;;
          ASSERT (G "g_dig$b" <=? G "g_dig" + BV.urem 64 (V "v") 10 &&? G "g_dig" + BV.urem 64 (V "v") 10 + 1 <=? G "g_dig$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         "$v" ::= V "x" ;;
         "$a" ::= V "e" + 0 ;;
         ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "out" ::= 1) ;;
      "v" ::= BV.udiv 64 (V "v") 10) (
      IF (V "fmt" ==? 2 ||? V "fmt" ==? 1) (
        WHEN (V "fmt" ==? 2) ("mc" ::= 2) ;;
        (("e" ::= V "e" + -1 ;;
          "e$b" ::= V "e$b" ;;
          "e$e" ::= V "e$e") ;;
         ("$a" ::= G "g_dig" + BV.urem 64 (V "v") 10 ;;
          ASSERT (G "g_dig$b" <=? G "g_dig" + BV.urem 64 (V "v") 10 &&? G "g_dig" + BV.urem 64 (V "v") 10 + 1 <=? G "g_dig$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         "$v" ::= V "x" ;;
         "$a" ::= V "e" + 0 ;;
         ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "v" ::= BV.udiv 64 (V "v") 10) (
        IF (V "fmt" ==? 4 ||? V "fmt" ==? 3) (
          WHEN (V "fmt" ==? 4) ("mc" ::= 2) ;;
          (("e" ::= V "e" + -1 ;;
            "e$b" ::= V "e$b" ;;
            "e$e" ::= V "e$e") ;;
           ("$a" ::= G "g_dig" + BV.band 64 (V "v") 15 ;;
            ASSERT (G "g_dig$b" <=? G "g_dig" + BV.band 64 (V "v") 15 &&? G "g_dig" + BV.band 64 (V "v") 15 + 1 <=? G "g_dig$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           "$v" ::= V "x" ;;
           "$a" ::= V "e" + 0 ;;
           ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "v" ::= BV.lshr 64 (V "v") 4) (
          "v" ::= 0))) ;;
    "cnt" ::= V "cnt" + 1 ;;
    WHEN (V "fmt" ==? 5 &&? V "cnt" ==? 5 &&? V "st" <? V "e") (
      IF (V "out" !=? 0) (
        ("e" ::= V "e" + -1 ;;
         "e$b" ::= V "e$b" ;;
         "e$e" ::= V "e$e") ;;
        "$v" ::= 46 ;;
        "$a" ::= V "e" + 0 ;;
        ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        WHEN (V "v" ==? 0) (
          ("e" ::= V "e" + -1 ;;
           "e$b" ::= V "e$b" ;;
           "e$e" ::= V "e$e") ;;
          "$v" ::= 48 ;;
          "$a" ::= V "e" + 0 ;;
          ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP)))) ;;
  (G "ret_num_str" ::= V "e" + 0 ;;
   G "ret_num_str$b" ::= V "e$b" ;;
   G "ret_num_str$e" ::= V "e$e") ;;
  RET

def arg_setBody : Cmd :=
  WHEN (V "k" >? 0 &&? V "k" <=? 8) (
    CALL "cat_cap" [V "pa" + 32 * (V "k" - 1), V "pa$b", V "pa$e", 32, 0, V "s" + 0, V "s$b", V "s$e"])

def arg_mgnedBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [24] ;;
   ("nb" ::= G "ret_alloca" + 0 ;;
    "nb$b" ::= G "ret_alloca$b" ;;
    "nb$e" ::= G "ret_alloca$e") ;;
   CALL "memset" [V "nb" + 0, V "nb$b", V "nb$e", 0, 24] ;;
   "u" ::= BV.cast 64 (V "v") ;;
   WHEN (V "v" <? 0) ("u" ::= BV.add 64 (BV.compl 64 (V "u")) 1) ;;
   CALL "num_str" [V "nb" + 0, V "nb$b", V "nb$e", V "nb" + 24, V "nb$b", V "nb$e", V "fmt", V "u"] ;;
   ("s" ::= G "ret_num_str" + 0 ;;
    "s$b" ::= G "ret_num_str$b" ;;
    "s$e" ::= G "ret_num_str$e") ;;
   WHEN (V "v" <? 0 &&? V "nb" <? V "s") (
     ("s" ::= V "s" + -1 ;;
      "s$b" ::= V "s$b" ;;
      "s$e" ::= V "s$e") ;;
     "$v" ::= 45 ;;
     "$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
   CALL "arg_set" [V "pa" + 0, V "pa$b", V "pa$e", V "k", V "s" + 0, V "s$b", V "s$e"]) ;;
  G "stk_top" ::= V "$sp"

def arg_unsignedBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [24] ;;
   ("nb" ::= G "ret_alloca" + 0 ;;
    "nb$b" ::= G "ret_alloca$b" ;;
    "nb$e" ::= G "ret_alloca$e") ;;
   CALL "memset" [V "nb" + 0, V "nb$b", V "nb$e", 0, 24] ;;
   CALL "num_str" [V "nb" + 0, V "nb$b", V "nb$e", V "nb" + 24, V "nb$b", V "nb$e", V "fmt", V "v"] ;;
   ("s" ::= G "ret_num_str" + 0 ;;
    "s$b" ::= G "ret_num_str$b" ;;
    "s$e" ::= G "ret_num_str$e") ;;
   CALL "arg_set" [V "pa" + 0, V "pa$b", V "pa$e", V "k", V "s" + 0, V "s$b", V "s$e"]) ;;
  G "stk_top" ::= V "$sp"

def note_fmtBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [192] ;;
   ("msg" ::= G "ret_alloca" + 0 ;;
    "msg$b" ::= G "ret_alloca$b" ;;
    "msg$e" ::= G "ret_alloca$e") ;;
   "i" ::= 0 ;;
   "go" ::= 0 ;;
   WHEN (V "i" <? 191) (
     ("$a" ::= V "m" + 0 ;;
      ASSERT (V "m$b" <=? V "m" + 0 &&? V "m" + 0 + 1 <=? V "m$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "x" !=? 0) ("go" ::= 1)) ;;
   WHILE (V "go" ==? 1) (
     "k" ::= 9 ;;
     "y" ::= 0 ;;
     WHEN (V "pa" !=? 0) (
       ("$a" ::= V "m" + 0 ;;
        ASSERT (V "m$b" <=? V "m" + 0 &&? V "m" + 0 + 1 <=? V "m$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "x" ==? 64) (
         ("$a" ::= V "m" + 1 ;;
          ASSERT (V "m$b" <=? V "m" + 1 &&? V "m" + 1 + 1 <=? V "m$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "x" !=? 0) ("y" ::= 1))) ;;
     WHEN (V "y" ==? 1) (
       ("m" ::= V "m" + 1 ;;
        "m$b" ::= V "m$b" ;;
        "m$e" ::= V "m$e") ;;
       ("$a" ::= V "m" + 0 ;;
        ASSERT (V "m$b" <=? V "m" + 0 &&? V "m" + 0 + 1 <=? V "m$e") ;;
        "pc" ::= A "mem" (V "$a") + 256 * 0) ;;
       "k" ::= 0 ;;
       ("$a" ::= G "g_par" + V "k" ;;
        ASSERT (G "g_par$b" <=? G "g_par" + V "k" &&? G "g_par" + V "k" + 1 <=? G "g_par$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "y" ::= 0 ;;
       WHEN (V "x" !=? V "pc") (
         ("$a" ::= G "g_par" + V "k" ;;
          ASSERT (G "g_par$b" <=? G "g_par" + V "k" &&? G "g_par" + V "k" + 1 <=? G "g_par$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "x" !=? 0) ("y" ::= 1)) ;;
       WHILE (V "y" ==? 1) (
         "k" ::= V "k" + 1 ;;
         ("$a" ::= G "g_par" + V "k" ;;
          ASSERT (G "g_par$b" <=? G "g_par" + V "k" &&? G "g_par" + V "k" + 1 <=? G "g_par$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         "y" ::= 0 ;;
         WHEN (V "x" !=? V "pc") (
           ("$a" ::= G "g_par" + V "k" ;;
            ASSERT (G "g_par$b" <=? G "g_par" + V "k" &&? G "g_par" + V "k" + 1 <=? G "g_par$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "x" !=? 0) ("y" ::= 1))) ;;
       WHEN (V "k" <? 8) (
         ("q" ::= V "pa" + 32 * V "k" ;;
          "q$b" ::= V "pa$b" ;;
          "q$e" ::= V "pa$e") ;;
         "qe" ::= V "pa" + 32 * V "k" + 32 ;;
         "y" ::= 0 ;;
         WHEN (V "i" <? 191) (
           ("$a" ::= V "q" + 0 ;;
            ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "x" !=? 0 &&? V "q" <? V "qe") ("y" ::= 1)) ;;
         WHILE (V "y" ==? 1) (
           ("$a" ::= V "q" + 0 ;;
            ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           ("$v" ::= V "x" ;;
            "$a" ::= V "msg" + V "i" ;;
            ASSERT (V "msg$b" <=? V "msg" + V "i" &&? V "msg" + V "i" + 1 <=? V "msg$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "i" ::= V "i" + 1 ;;
           ("q" ::= V "q" + 1 ;;
            "q$b" ::= V "q$b" ;;
            "q$e" ::= V "q$e") ;;
           "y" ::= 0 ;;
           WHEN (V "i" <? 191) (
             ("$a" ::= V "q" + 0 ;;
              ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
              "x" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "x" !=? 0 &&? V "q" <? V "qe") ("y" ::= 1))) ;;
         "m" ::= V "m" + 1 ;;
         "m$b" ::= V "m$b" ;;
         "m$e" ::= V "m$e")) ;;
     WHEN (V "k" >=? 8) (
       ("$a" ::= V "m" + 0 ;;
        ASSERT (V "m$b" <=? V "m" + 0 &&? V "m" + 0 + 1 <=? V "m$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$v" ::= V "x" ;;
        "$a" ::= V "msg" + V "i" ;;
        ASSERT (V "msg$b" <=? V "msg" + V "i" &&? V "msg" + V "i" + 1 <=? V "msg$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "i" ::= V "i" + 1 ;;
       "m" ::= V "m" + 1 ;;
       "m$b" ::= V "m$b" ;;
       "m$e" ::= V "m$e") ;;
     "go" ::= 0 ;;
     WHEN (V "i" <? 191) (
       ("$a" ::= V "m" + 0 ;;
        ASSERT (V "m$b" <=? V "m" + 0 &&? V "m" + 0 + 1 <=? V "m$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "x" !=? 0) ("go" ::= 1))) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "msg" + V "i" ;;
    ASSERT (V "msg$b" <=? V "msg" + V "i" &&? V "msg" + V "i" + 1 <=? V "msg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "note" [V "c" + 0, V "c$b", V "c$e", V "msg" + 0, V "msg$b", V "msg$e"]) ;;
  G "stk_top" ::= V "$sp"

def mk_strBody : Cmd :=
  CALL "malloc" [BV.add 64 (V "k") 1] ;;
  ("t" ::= G "ret_malloc" + 0 ;;
   "t$b" ::= G "ret_malloc$b" ;;
   "t$e" ::= G "ret_malloc$e") ;;
  WHEN (V "t" ==? 0) (
    (G "ret_mk_str" ::= 0 ;;
     G "ret_mk_str$b" ::= 0 ;;
     G "ret_mk_str$e" ::= 0) ;;
    RET) ;;
  CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "p" + 0, V "p$b", V "p$e", V "k"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "t" + V "k" ;;
   ASSERT (V "t$b" <=? V "t" + V "k" &&? V "t" + V "k" + 1 <=? V "t$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_mk_str" ::= V "t" + 0 ;;
   G "ret_mk_str$b" ::= V "t$b" ;;
   G "ret_mk_str$e" ::= V "t$e") ;;
  RET

def mk_starsBody : Cmd :=
  CALL "malloc" [V "size"] ;;
  ("b" ::= G "ret_malloc" + 0 ;;
   "b$b" ::= G "ret_malloc$b" ;;
   "b$e" ::= G "ret_malloc$e") ;;
  WHEN (V "b" ==? 0) (
    (G "ret_mk_stars" ::= 0 ;;
     G "ret_mk_stars$b" ::= 0 ;;
     G "ret_mk_stars$e" ::= 0) ;;
    RET) ;;
  CALL "memset" [V "b" + 0, V "b$b", V "b$e", 42, V "size"] ;;
  (G "ret_mk_stars" ::= V "b" + 0 ;;
   G "ret_mk_stars$b" ::= V "b$b" ;;
   G "ret_mk_stars$e" ::= V "b$e") ;;
  RET

def noteBody : Cmd :=
  WHEN (V "c" !=? 0) (
    ("$a" ::= V "c" + 232 ;;
     ASSERT (V "c$b" <=? V "c" + 232 &&? V "c" + 232 + 8 <=? V "c$e") ;;
     "f" ::= A "mem" (V "$a") ;;
     "f$b" ::= A "mbase" (V "$a") ;;
     "f$e" ::= A "mend" (V "$a")) ;;
    IF (V "f" !=? 0) (
      CALL "note_sink" [V "c" + 0, V "c$b", V "c$e", V "m" + 0, V "m$b", V "m$e"]) (
      CALL "note_default" [V "c" + 0, V "c$b", V "c$e", V "m" + 0, V "m$b", V "m$e"]))

def note_sinkBody : Cmd :=
  SKIP

def note_defaultBody : Cmd :=
  SKIP

def failBody : Cmd :=
  WHEN (V "c" !=? 0) (
    ("$a" ::= V "c" + 224 ;;
     ASSERT (V "c$b" <=? V "c" + 224 &&? V "c" + 224 + 8 <=? V "c$e") ;;
     "f" ::= A "mem" (V "$a") ;;
     "f$b" ::= A "mbase" (V "$a") ;;
     "f$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "f" !=? 0) (
      CALL "fail_sink" [V "c" + 0, V "c$b", V "c$e", V "m" + 0, V "m$b", V "m$e"])) ;;
  G "g_jmp" ::= 1

def fail_sinkBody : Cmd :=
  SKIP

def mk_ctxBody : Cmd :=
  CALL "calloc" [1, 1232] ;;
  ("c" ::= G "ret_calloc" + 0 ;;
   "c$b" ::= G "ret_calloc$b" ;;
   "c$e" ::= G "ret_calloc$e") ;;
  WHEN (V "c" ==? 0) (
    (G "ret_mk_ctx" ::= 0 ;;
     G "ret_mk_ctx$b" ::= 0 ;;
     G "ret_mk_ctx$e" ::= 0) ;;
    RET) ;;
  ("f" ::= 1 ;;
   "f$b" ::= 0 ;;
   "f$e" ::= 0) ;;
  ("$v" ::= V "f" ;;
   "$a" ::= V "c" + 232 ;;
   ASSERT (V "c$b" <=? V "c" + 232 &&? V "c" + 232 + 8 <=? V "c$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
   "mend"⟦V "$a"⟧ ::= V "f$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("f" ::= 2 ;;
   "f$b" ::= 0 ;;
   "f$e" ::= 0) ;;
  ("$v" ::= V "f" ;;
   "$a" ::= V "c" + 224 ;;
   ASSERT (V "c$b" <=? V "c" + 224 &&? V "c" + 224 + 8 <=? V "c$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
   "mend"⟦V "$a"⟧ ::= V "f$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  (G "ret_mk_ctx" ::= V "c" + 0 ;;
   G "ret_mk_ctx$b" ::= V "c$b" ;;
   G "ret_mk_ctx$e" ::= V "c$e") ;;
  RET

def mk_t8Body : Cmd :=
  CALL "malloc" [256] ;;
  ("t" ::= G "ret_malloc" + 0 ;;
   "t$b" ::= G "ret_malloc$b" ;;
   "t$e" ::= G "ret_malloc$e") ;;
  WHEN (V "t" ==? 0) (
    (G "ret_mk_t8" ::= 0 ;;
     G "ret_mk_t8$b" ::= 0 ;;
     G "ret_mk_t8$e" ::= 0) ;;
    RET) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 256) (
    ("$v" ::= BV.cast 8 (V "a" * V "i" + V "b") ;;
     "$a" ::= V "t" + V "i" ;;
     ASSERT (V "t$b" <=? V "t" + V "i" &&? V "t" + V "i" + 1 <=? V "t$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "i" ::= V "i" + 1) ;;
  (G "ret_mk_t8" ::= V "t" + 0 ;;
   G "ret_mk_t8$b" ::= V "t$b" ;;
   G "ret_mk_t8$e" ::= V "t$e") ;;
  RET

def mk_t16Body : Cmd :=
  "n" ::= BV.shl 32 1 (8 - V "sh") ;;
  CALL "malloc" [V "n" * 8] ;;
  ("t" ::= G "ret_malloc" + 0 ;;
   "t$b" ::= G "ret_malloc$b" ;;
   "t$e" ::= G "ret_malloc$e") ;;
  WHEN (V "t" ==? 0) (
    (G "ret_mk_t16" ::= 0 ;;
     G "ret_mk_t16$b" ::= 0 ;;
     G "ret_mk_t16$e" ::= 0) ;;
    RET) ;;
  "r" ::= 0 ;;
  WHILE (V "r" <? V "n") (
    CALL "malloc" [512] ;;
    ("q" ::= G "ret_malloc" + 0 ;;
     "q$b" ::= G "ret_malloc$b" ;;
     "q$e" ::= G "ret_malloc$e") ;;
    ("$v" ::= V "q" ;;
     "$a" ::= V "t" + 8 * V "r" ;;
     ASSERT (V "t$b" <=? V "t" + 8 * V "r" &&? V "t" + 8 * V "r" + 8 <=? V "t$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "q$b" ;;
     "mend"⟦V "$a"⟧ ::= V "q$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    WHEN (V "q" ==? 0) (
      (G "ret_mk_t16" ::= 0 ;;
       G "ret_mk_t16$b" ::= 0 ;;
       G "ret_mk_t16$e" ::= 0) ;;
      RET) ;;
    "j" ::= 0 ;;
    WHILE (V "j" <? 256) (
      ("$v" ::= BV.cast 16 (V "a" * (256 * V "r" + V "j") + V "b") ;;
       "$a" ::= V "q" + 2 * V "j" ;;
       ASSERT (V "q$b" <=? V "q" + 2 * V "j" &&? V "q" + 2 * V "j" + 2 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      "j" ::= V "j" + 1) ;;
    "r" ::= V "r" + 1) ;;
  (G "ret_mk_t16" ::= V "t" + 0 ;;
   G "ret_mk_t16$b" ::= V "t$b" ;;
   G "ret_mk_t16$e" ::= V "t$e") ;;
  RET

/-- Normalising a text key, in place into a fresh buffer (`key_clean`): kept
bytes are 33 to 126 and 161 to 255; runs of other bytes become one space;
leading and trailing spaces go; at most 79 bytes. A warning (with the key and
the first bad byte in hexadecimal as parameters) reports a change. The
harness: a context, the key NULL when `in[0] = 255`,
else a 0-terminated copy of the rest of the input, an output of 80 bytes
(all 0x2a). The result and the 80 bytes are printed. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_cat_cap" : GVar), ("ret_num_str" : GVar), ("ret_num_str$b" : GVar), ("ret_num_str$e" : GVar), ("g_dig" : GVar), ("g_dig$b" : GVar), ("g_dig$e" : GVar), ("g_par" : GVar), ("g_par$b" : GVar), ("g_par$e" : GVar), ("ret_mk_str" : GVar), ("ret_mk_str$b" : GVar), ("ret_mk_str$e" : GVar), ("ret_mk_stars" : GVar), ("ret_mk_stars$b" : GVar), ("ret_mk_stars$e" : GVar), ("ret_mk_ctx" : GVar), ("ret_mk_ctx$b" : GVar), ("ret_mk_ctx$e" : GVar), ("ret_mk_t8" : GVar), ("ret_mk_t8$b" : GVar), ("ret_mk_t8$e" : GVar), ("ret_mk_t16" : GVar), ("ret_mk_t16$b" : GVar), ("ret_mk_t16$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_ta" : GVar), ("h_ta$b" : GVar), ("h_ta$e" : GVar), ("h_tb" : GVar), ("h_tb$b" : GVar), ("h_tb$e" : GVar), ("h_tc" : GVar), ("h_tc$b" : GVar), ("h_tc$e" : GVar), ("h_td" : GVar), ("h_td$b" : GVar), ("h_td$e" : GVar), ("h_te" : GVar), ("h_te$b" : GVar), ("h_te$e" : GVar), ("h_tf" : GVar), ("h_tf$b" : GVar), ("h_tf$e" : GVar), ("h_sh" : GVar), ("g_jmp" : GVar), ("g_tpl" : GVar), ("g_tpl$b" : GVar), ("g_tpl$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("ret_key_clean" : GVar)]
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
    (("main", proc [] ["x", "$a", "$v"] mainBody) : PName × Proc),
    (("key_clean", proc ["c", "c$b", "c$e", "key", "key$b", "key$e", "nk", "nk$b", "nk$e"] ["ok", "ok$b", "ok$e", "pa", "pa$b", "pa$e", "kl", "bad", "sp", "ch", "x", "$a", "$v", "$sp"] key_cleanBody) : PName × Proc),
    (("cat_cap", proc ["b", "b$b", "b$e", "size", "pos", "s", "s$b", "s$e"] ["x", "$a", "$v"] cat_capBody) : PName × Proc),
    (("num_str", proc ["st", "st$b", "st$e", "e", "e$b", "e$e", "fmt", "v"] ["cnt", "mc", "out", "x", "$a", "$v"] num_strBody) : PName × Proc),
    (("arg_set", proc ["pa", "pa$b", "pa$e", "k", "s", "s$b", "s$e"] ["$a", "$v"] arg_setBody) : PName × Proc),
    (("arg_mgned", proc ["pa", "pa$b", "pa$e", "k", "fmt", "v"] ["nb", "nb$b", "nb$e", "s", "s$b", "s$e", "u", "$a", "$v", "$sp"] arg_mgnedBody) : PName × Proc),
    (("arg_unsigned", proc ["pa", "pa$b", "pa$e", "k", "fmt", "v"] ["nb", "nb$b", "nb$e", "s", "s$b", "s$e", "$a", "$v", "$sp"] arg_unsignedBody) : PName × Proc),
    (("note_fmt", proc ["c", "c$b", "c$e", "pa", "pa$b", "pa$e", "m", "m$b", "m$e"] [("msg" : Var), ("msg$b" : Var), ("msg$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("qe" : Var), ("qe$b" : Var), ("qe$e" : Var), ("i" : Var), ("x" : Var), ("y" : Var), ("pc" : Var), ("k" : Var), ("go" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] note_fmtBody) : PName × Proc),
    (("mk_str", proc ["p", "p$b", "p$e", "k"] ["t", "t$b", "t$e", "$a", "$v"] mk_strBody) : PName × Proc),
    (("mk_stars", proc ["size"] ["b", "b$b", "b$e", "$a", "$v"] mk_starsBody) : PName × Proc),
    (("note", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["f", "f$b", "f$e", "$a", "$v"] noteBody) : PName × Proc),
    (("note_sink", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["$a", "$v"] note_sinkBody) : PName × Proc),
    (("note_default", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["$a", "$v"] note_defaultBody) : PName × Proc),
    (("fail", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["f", "f$b", "f$e", "$a", "$v"] failBody) : PName × Proc),
    (("fail_sink", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["$a", "$v"] fail_sinkBody) : PName × Proc),
    (("mk_ctx", proc [] ["c", "c$b", "c$e", "f", "f$b", "f$e", "$a", "$v"] mk_ctxBody) : PName × Proc),
    (("mk_t8", proc ["a", "b"] ["t", "t$b", "t$e", "i", "$a", "$v"] mk_t8Body) : PName × Proc),
    (("mk_t16", proc ["sh", "a", "b"] ["t", "t$b", "t$e", "q", "q$b", "q$e", "n", "r", "j", "$a", "$v"] mk_t16Body) : PName × Proc)]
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

end LHL.Bench.Memsafe.T3943
