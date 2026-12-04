/-
  memsafe benchmark `memsafe_032`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T032Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-2-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T032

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
  (CALL "galloc" [32] ;;
   (G "step_up" ::= G "ret_galloc" + 0 ;;
    G "step_up$b" ::= G "ret_galloc$b" ;;
    G "step_up$e" ::= G "ret_galloc$e") ;;
   CALL "galloc" [32] ;;
   (G "step_down" ::= G "ret_galloc" + 0 ;;
    G "step_down$b" ::= G "ret_galloc$b" ;;
    G "step_down$e" ::= G "ret_galloc$e") ;;
   (("$v" ::= 0 ;;
     "$a" ::= G "step_up" + 0 ;;
     ASSERT (G "step_up$b" <=? G "step_up" + 0 &&? G "step_up" + 0 + 4 <=? G "step_up$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "step_up" + 4 ;;
     ASSERT (G "step_up$b" <=? G "step_up" + 4 &&? G "step_up" + 4 + 4 <=? G "step_up$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "step_up" + 8 ;;
     ASSERT (G "step_up$b" <=? G "step_up" + 8 &&? G "step_up" + 8 + 4 <=? G "step_up$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "step_up" + 12 ;;
     ASSERT (G "step_up$b" <=? G "step_up" + 12 &&? G "step_up" + 12 + 4 <=? G "step_up$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "step_up" + 16 ;;
     ASSERT (G "step_up$b" <=? G "step_up" + 16 &&? G "step_up" + 16 + 4 <=? G "step_up$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "step_up" + 20 ;;
     ASSERT (G "step_up$b" <=? G "step_up" + 20 &&? G "step_up" + 20 + 4 <=? G "step_up$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "step_up" + 24 ;;
     ASSERT (G "step_up$b" <=? G "step_up" + 24 &&? G "step_up" + 24 + 4 <=? G "step_up$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 4 ;;
     "$a" ::= G "step_up" + 28 ;;
     ASSERT (G "step_up$b" <=? G "step_up" + 28 &&? G "step_up" + 28 + 4 <=? G "step_up$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "step_down" + 0 ;;
    ASSERT (G "step_down$b" <=? G "step_down" + 0 &&? G "step_down" + 0 + 4 <=? G "step_down$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "step_down" + 4 ;;
    ASSERT (G "step_down$b" <=? G "step_down" + 4 &&? G "step_down" + 4 + 4 <=? G "step_down$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "step_down" + 8 ;;
    ASSERT (G "step_down$b" <=? G "step_down" + 8 &&? G "step_down" + 8 + 4 <=? G "step_down$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= (Expr.lit (-1)) ;;
    "$a" ::= G "step_down" + 12 ;;
    ASSERT (G "step_down$b" <=? G "step_down" + 12 &&? G "step_down" + 12 + 4 <=? G "step_down$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= (Expr.lit (-4)) ;;
    "$a" ::= G "step_down" + 16 ;;
    ASSERT (G "step_down$b" <=? G "step_down" + 16 &&? G "step_down" + 16 + 4 <=? G "step_down$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "step_down" + 20 ;;
    ASSERT (G "step_down$b" <=? G "step_down" + 20 &&? G "step_down" + 20 + 4 <=? G "step_down$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "step_down" + 24 ;;
    ASSERT (G "step_down$b" <=? G "step_down" + 24 &&? G "step_down" + 24 + 4 <=? G "step_down$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "step_down" + 28 ;;
    ASSERT (G "step_down$b" <=? G "step_down" + 28 &&? G "step_down" + 28 + 4 <=? G "step_down$e") ;;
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
    CALL "calloc" [1, G "h_cap"] ;;
    (G "h_dst" ::= G "ret_calloc" + 0 ;;
     G "h_dst$b" ::= G "ret_calloc$b" ;;
     G "h_dst$e" ::= G "ret_calloc$e") ;;
    CALL "decode_prefix" [G "$in" + 1, G "$in$b", G "$in$e", G "h_dst" + 0, G "h_dst$b", G "h_dst$e", G "$n" - 1, G "h_cap", G "h_cap"] ;;
    G "h_r" ::= G "ret_decode_prefix")

def decode_prefixBody : Cmd :=
  WHEN (V "want" <? V "room") ("room" ::= V "want") ;;
  CALL "decode_core" [V "src" + 0, V "src$b", V "src$e", V "dst" + 0, V "dst$b", V "dst$e", V "comp_bytes", V "room"] ;;
  G "ret_decode_prefix" ::= G "ret_decode_core" ;;
  RET

def decode_coreBody : Cmd :=
  WHEN (V "src" ==? 0 ||? V "dst_bytes" <? 0) (
    G "ret_decode_core" ::= -1 ;;
    RET) ;;
  ("ip" ::= V "src" + 0 ;;
   "ip$b" ::= V "src$b" ;;
   "ip$e" ::= V "src$e") ;;
  ("in_end" ::= V "ip" + V "src_bytes" ;;
   "in_end$b" ::= V "ip$b" ;;
   "in_end$e" ::= V "ip$e") ;;
  ("op" ::= V "dst" + 0 ;;
   "op$b" ::= V "dst$b" ;;
   "op$e" ::= V "dst$e") ;;
  ("out_end" ::= V "op" + V "dst_bytes" ;;
   "out_end$b" ::= V "op$b" ;;
   "out_end$e" ::= V "op$e") ;;
  ("fast_in_end" ::= V "in_end" + (-14 - 2) ;;
   "fast_in_end$b" ::= V "in_end$b" ;;
   "fast_in_end$e" ::= V "in_end$e") ;;
  ("fast_out_end" ::= V "out_end" + (-14 - 18) ;;
   "fast_out_end$b" ::= V "out_end$b" ;;
   "fast_out_end$e" ::= V "out_end$e") ;;
  WHEN (V "dst_bytes" ==? 0) (
    G "ret_decode_core" ::= 0 ;;
    RET) ;;
  WHEN (V "src_bytes" ==? 0) (
    G "ret_decode_core" ::= -1 ;;
    RET) ;;
  IF (V "out_end" - V "op" <? 64) ("pc" ::= 0) ("pc" ::= 5) ;;
  WHILE (V "pc" ==? 5) (
    ("$a" ::= V "ip" + 0 ;;
     ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
     "token" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("ip" ::= V "ip" + 1 ;;
     "ip$b" ::= V "ip$b" ;;
     "ip$e" ::= V "ip$e") ;;
    "length" ::= BV.lshr 64 (V "token") 4 ;;
    IF (V "length" ==? 15) (
      (CALL "read_run_len" [V "ip" + 0, V "ip$b", V "ip$e", V "in_end" + -15, V "in_end$b", V "in_end$e", 1] ;;
       ("ip" ::= G "ret_read_run_len_at" + 0 ;;
        "ip$b" ::= G "ret_read_run_len_at$b" ;;
        "ip$e" ::= G "ret_read_run_len_at$e") ;;
       "addl" ::= G "ret_read_run_len" ;;
       WHEN (V "addl" ==? 18446744073709551615) (
         "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
         WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
         G "ret_decode_core" ::= V "r" - 1 ;;
         RET) ;;
       "length" ::= BV.add 64 (V "length") (V "addl")) ;;
      WHEN (BV.add 64 (V "op") (V "length") <? V "op") (
        "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
        WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
        G "ret_decode_core" ::= V "r" - 1 ;;
        RET) ;;
      WHEN (BV.add 64 (V "ip") (V "length") <? V "ip") (
        "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
        WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
        G "ret_decode_core" ::= V "r" - 1 ;;
        RET) ;;
      ("cpy" ::= V "op" + V "length" ;;
       "cpy$b" ::= V "op$b" ;;
       "cpy$e" ::= V "op$e") ;;
      IF (V "out_end" - 32 <? V "cpy" ||? V "in_end" - 32 <? V "ip" + V "length") (
        "pc" ::= 1) (
        CALL "copy_wide32" [V "op" + 0, V "op$b", V "op$e", V "ip" + 0, V "ip$b", V "ip$e", V "cpy" + 0, V "cpy$b", V "cpy$e"] ;;
        ("ip" ::= V "ip" + V "length" ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        "op" ::= V "cpy" + 0 ;;
        "op$b" ::= V "cpy$b" ;;
        "op$e" ::= V "cpy$e")) (
      ("cpy" ::= V "op" + V "length" ;;
       "cpy$b" ::= V "op$b" ;;
       "cpy$e" ::= V "op$e") ;;
      IF (V "in_end" - (16 + 1) <? V "ip") (
        "pc" ::= 1) (
        (("$a" ::= V "ip" + 0 ;;
          ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 16 <=? V "ip$e") ;;
          "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))))))))))) ;;
         "$v" ::= V "t" ;;
         "$a" ::= V "op" + 0 ;;
         ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 16 <=? V "op$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         "mem"⟦V "$a" + 8⟧ ::= BV.cast 8 (V "$v" / 18446744073709551616) ;;
         "mem"⟦V "$a" + 9⟧ ::= BV.cast 8 (V "$v" / 4722366482869645213696) ;;
         "mem"⟦V "$a" + 10⟧ ::= BV.cast 8 (V "$v" / 1208925819614629174706176) ;;
         "mem"⟦V "$a" + 11⟧ ::= BV.cast 8 (V "$v" / 309485009821345068724781056) ;;
         "mem"⟦V "$a" + 12⟧ ::= BV.cast 8 (V "$v" / 79228162514264337593543950336) ;;
         "mem"⟦V "$a" + 13⟧ ::= BV.cast 8 (V "$v" / 20282409603651670423947251286016) ;;
         "mem"⟦V "$a" + 14⟧ ::= BV.cast 8 (V "$v" / 5192296858534827628530496329220096) ;;
         "mem"⟦V "$a" + 15⟧ ::= BV.cast 8 (V "$v" / 1329227995784915872903807060280344576) ;;
         SKIP) ;;
        ("ip" ::= V "ip" + V "length" ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        "op" ::= V "cpy" + 0 ;;
        "op$b" ::= V "cpy$b" ;;
        "op$e" ::= V "cpy$e")) ;;
    WHEN (V "pc" ==? 5) (
      ("$a" ::= V "ip" + 0 ;;
       ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 2 <=? V "ip$e") ;;
       "offset" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("ip" ::= V "ip" + 2 ;;
       "ip$b" ::= V "ip$b" ;;
       "ip$e" ::= V "ip$e") ;;
      ("match" ::= V "op" + -V "offset" ;;
       "match$b" ::= V "op$b" ;;
       "match$e" ::= V "op$e") ;;
      "length" ::= BV.band 64 (V "token") 15 ;;
      IF (V "length" ==? 15) (
        (CALL "read_run_len" [V "ip" + 0, V "ip$b", V "ip$e", V "in_end" + (1 - 5), V "in_end$b", V "in_end$e", 0] ;;
         ("ip" ::= G "ret_read_run_len_at" + 0 ;;
          "ip$b" ::= G "ret_read_run_len_at$b" ;;
          "ip$e" ::= G "ret_read_run_len_at$e") ;;
         "addl" ::= G "ret_read_run_len" ;;
         WHEN (V "addl" ==? 18446744073709551615) (
           "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
           WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
           G "ret_decode_core" ::= V "r" - 1 ;;
           RET) ;;
         "length" ::= BV.add 64 (V "length") (V "addl")) ;;
        "length" ::= BV.add 64 (V "length") 4 ;;
        WHEN (BV.add 64 (V "op") (V "length") <? V "op") (
          "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
          WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
          G "ret_decode_core" ::= V "r" - 1 ;;
          RET) ;;
        WHEN (V "match" <? V "dst") (
          "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
          WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
          G "ret_decode_core" ::= V "r" - 1 ;;
          RET) ;;
        WHEN (V "out_end" - 64 <=? V "op" + V "length") ("pc" ::= 3)) (
        "length" ::= BV.add 64 (V "length") 4 ;;
        IF (V "out_end" - 64 <=? V "op" + V "length") (
          "pc" ::= 3) (
          WHEN (V "dst" <=? V "match") (
            WHEN (V "offset" >=? 8) (
              (("$a" ::= V "match" + 0 ;;
                ASSERT (V "match$b" <=? V "match" + 0 &&? V "match" + 0 + 8 <=? V "match$e") ;;
                "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
               "$v" ::= V "t" ;;
               "$a" ::= V "op" + 0 ;;
               ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 8 <=? V "op$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              (("$a" ::= V "match" + 8 ;;
                ASSERT (V "match$b" <=? V "match" + 8 &&? V "match" + 8 + 8 <=? V "match$e") ;;
                "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
               "$v" ::= V "t" ;;
               "$a" ::= V "op" + 8 ;;
               ASSERT (V "op$b" <=? V "op" + 8 &&? V "op" + 8 + 8 <=? V "op$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
               "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
               "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
               "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
               SKIP) ;;
              (("$a" ::= V "match" + 16 ;;
                ASSERT (V "match$b" <=? V "match" + 16 &&? V "match" + 16 + 2 <=? V "match$e") ;;
                "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
               "$v" ::= V "t" ;;
               "$a" ::= V "op" + 16 ;;
               ASSERT (V "op$b" <=? V "op" + 16 &&? V "op" + 16 + 2 <=? V "op$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               SKIP) ;;
              ("op" ::= V "op" + V "length" ;;
               "op$b" ::= V "op$b" ;;
               "op$e" ::= V "op$e") ;;
              "pc" ::= 6)))) ;;
      WHEN (V "pc" ==? 5) (
        WHEN (V "match" <? V "dst") (
          "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
          WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
          G "ret_decode_core" ::= V "r" - 1 ;;
          RET) ;;
        ("cpy" ::= V "op" + V "length" ;;
         "cpy$b" ::= V "op$b" ;;
         "cpy$e" ::= V "op$e") ;;
        IF (V "offset" <? 16) (
          CALL "echo_copy" [V "op" + 0, V "op$b", V "op$e", V "match" + 0, V "match$b", V "match$e", V "cpy" + 0, V "cpy$b", V "cpy$e", V "offset"]) (
          CALL "copy_wide32" [V "op" + 0, V "op$b", V "op$e", V "match" + 0, V "match$b", V "match$e", V "cpy" + 0, V "cpy$b", V "cpy$e"]) ;;
        "op" ::= V "cpy" + 0 ;;
        "op$b" ::= V "cpy$b" ;;
        "op$e" ::= V "cpy$e")) ;;
    WHEN (V "pc" ==? 6) ("pc" ::= 5)) ;;
  WHILE (V "pc" <=? 3) (
    WHEN (V "pc" ==? 0) (
      ("$a" ::= V "ip" + 0 ;;
       ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
       "token" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("ip" ::= V "ip" + 1 ;;
       "ip$b" ::= V "ip$b" ;;
       "ip$e" ::= V "ip$e") ;;
      "length" ::= BV.lshr 64 (V "token") 4 ;;
      IF (V "length" !=? 15 &&? (V "ip" <? V "fast_in_end" &&? V "op" <=? V "fast_out_end")) (
        (("$a" ::= V "ip" + 0 ;;
          ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 16 <=? V "ip$e") ;;
          "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))))))))))) ;;
         "$v" ::= V "t" ;;
         "$a" ::= V "op" + 0 ;;
         ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 16 <=? V "op$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         "mem"⟦V "$a" + 8⟧ ::= BV.cast 8 (V "$v" / 18446744073709551616) ;;
         "mem"⟦V "$a" + 9⟧ ::= BV.cast 8 (V "$v" / 4722366482869645213696) ;;
         "mem"⟦V "$a" + 10⟧ ::= BV.cast 8 (V "$v" / 1208925819614629174706176) ;;
         "mem"⟦V "$a" + 11⟧ ::= BV.cast 8 (V "$v" / 309485009821345068724781056) ;;
         "mem"⟦V "$a" + 12⟧ ::= BV.cast 8 (V "$v" / 79228162514264337593543950336) ;;
         "mem"⟦V "$a" + 13⟧ ::= BV.cast 8 (V "$v" / 20282409603651670423947251286016) ;;
         "mem"⟦V "$a" + 14⟧ ::= BV.cast 8 (V "$v" / 5192296858534827628530496329220096) ;;
         "mem"⟦V "$a" + 15⟧ ::= BV.cast 8 (V "$v" / 1329227995784915872903807060280344576) ;;
         SKIP) ;;
        ("op" ::= V "op" + V "length" ;;
         "op$b" ::= V "op$b" ;;
         "op$e" ::= V "op$e") ;;
        ("ip" ::= V "ip" + V "length" ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        "length" ::= BV.band 64 (V "token") 15 ;;
        ("$a" ::= V "ip" + 0 ;;
         ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 2 <=? V "ip$e") ;;
         "offset" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("ip" ::= V "ip" + 2 ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        ("match" ::= V "op" + -V "offset" ;;
         "match$b" ::= V "op$b" ;;
         "match$e" ::= V "op$e") ;;
        IF (V "length" !=? 15 &&? V "offset" >=? 8 &&? V "dst" <=? V "match") (
          (("$a" ::= V "match" + 0 ;;
            ASSERT (V "match$b" <=? V "match" + 0 &&? V "match" + 0 + 8 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 0 ;;
           ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 8 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          (("$a" ::= V "match" + 8 ;;
            ASSERT (V "match$b" <=? V "match" + 8 &&? V "match" + 8 + 8 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 8 ;;
           ASSERT (V "op$b" <=? V "op" + 8 &&? V "op" + 8 + 8 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          (("$a" ::= V "match" + 16 ;;
            ASSERT (V "match$b" <=? V "match" + 16 &&? V "match" + 16 + 2 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 16 ;;
           ASSERT (V "op$b" <=? V "op" + 16 &&? V "op" + 16 + 2 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           SKIP) ;;
          "op" ::= V "op" + (V "length" + 4) ;;
          "op$b" ::= V "op$b" ;;
          "op$e" ::= V "op$e") (
          "pc" ::= 2)) (
        WHEN (V "length" ==? 15) (
          (CALL "read_run_len" [V "ip" + 0, V "ip$b", V "ip$e", V "in_end" + -15, V "in_end$b", V "in_end$e", 1] ;;
           ("ip" ::= G "ret_read_run_len_at" + 0 ;;
            "ip$b" ::= G "ret_read_run_len_at$b" ;;
            "ip$e" ::= G "ret_read_run_len_at$e") ;;
           "addl" ::= G "ret_read_run_len" ;;
           WHEN (V "addl" ==? 18446744073709551615) (
             "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
             WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
             G "ret_decode_core" ::= V "r" - 1 ;;
             RET) ;;
           "length" ::= BV.add 64 (V "length") (V "addl")) ;;
          WHEN (BV.add 64 (V "op") (V "length") <? V "op") (
            "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
            WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
            G "ret_decode_core" ::= V "r" - 1 ;;
            RET) ;;
          WHEN (BV.add 64 (V "ip") (V "length") <? V "ip") (
            "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
            WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
            G "ret_decode_core" ::= V "r" - 1 ;;
            RET)) ;;
        ("cpy" ::= V "op" + V "length" ;;
         "cpy$b" ::= V "op$b" ;;
         "cpy$e" ::= V "op$e") ;;
        "pc" ::= 1)) ;;
    WHEN (V "pc" ==? 1) (
      IF (V "out_end" - 12 <? V "cpy" ||? V "in_end" - (2 + 1 + 5) <? V "ip" + V "length") (
        (WHEN (V "in_end" <? V "ip" + V "length") (
           "length" ::= BV.cast 64 (V "in_end" - V "ip") ;;
           "cpy" ::= V "op" + V "length" ;;
           "cpy$b" ::= V "op$b" ;;
           "cpy$e" ::= V "op$e") ;;
         WHEN (V "out_end" <? V "cpy") (
           ("cpy" ::= V "out_end" + 0 ;;
            "cpy$b" ::= V "out_end$b" ;;
            "cpy$e" ::= V "out_end$e") ;;
           "length" ::= BV.cast 64 (V "out_end" - V "op"))) ;;
        CALL "memmove" [V "op" + 0, V "op$b", V "op$e", V "ip" + 0, V "ip$b", V "ip$e", V "length"] ;;
        ("ip" ::= V "ip" + V "length" ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        ("op" ::= V "op" + V "length" ;;
         "op$b" ::= V "op$b" ;;
         "op$e" ::= V "op$e") ;;
        WHEN (V "cpy" ==? V "out_end" ||? V "in_end" - 2 <=? V "ip") ("pc" ::= 4)) (
        CALL "copy_wide8" [V "op" + 0, V "op$b", V "op$e", V "ip" + 0, V "ip$b", V "ip$e", V "cpy" + 0, V "cpy$b", V "cpy$e"] ;;
        ("ip" ::= V "ip" + V "length" ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        "op" ::= V "cpy" + 0 ;;
        "op$b" ::= V "cpy$b" ;;
        "op$e" ::= V "cpy$e") ;;
      WHEN (V "pc" ==? 1) (
        ("$a" ::= V "ip" + 0 ;;
         ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 2 <=? V "ip$e") ;;
         "offset" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("ip" ::= V "ip" + 2 ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        ("match" ::= V "op" + -V "offset" ;;
         "match$b" ::= V "op$b" ;;
         "match$e" ::= V "op$e") ;;
        "length" ::= BV.band 64 (V "token") 15 ;;
        "pc" ::= 2)) ;;
    WHEN (V "pc" ==? 2) (
      WHEN (V "length" ==? 15) (
        (CALL "read_run_len" [V "ip" + 0, V "ip$b", V "ip$e", V "in_end" + (1 - 5), V "in_end$b", V "in_end$e", 0] ;;
         ("ip" ::= G "ret_read_run_len_at" + 0 ;;
          "ip$b" ::= G "ret_read_run_len_at$b" ;;
          "ip$e" ::= G "ret_read_run_len_at$e") ;;
         "addl" ::= G "ret_read_run_len" ;;
         WHEN (V "addl" ==? 18446744073709551615) (
           "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
           WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
           G "ret_decode_core" ::= V "r" - 1 ;;
           RET) ;;
         "length" ::= BV.add 64 (V "length") (V "addl")) ;;
        WHEN (BV.add 64 (V "op") (V "length") <? V "op") (
          "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
          WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
          G "ret_decode_core" ::= V "r" - 1 ;;
          RET)) ;;
      "length" ::= BV.add 64 (V "length") 4 ;;
      "pc" ::= 3) ;;
    WHEN (V "pc" ==? 3) (
      WHEN (V "match" <? V "dst") (
        "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
        WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
        G "ret_decode_core" ::= V "r" - 1 ;;
        RET) ;;
      ("cpy" ::= V "op" + V "length" ;;
       "cpy$b" ::= V "op$b" ;;
       "cpy$e" ::= V "op$e") ;;
      IF (V "out_end" - 12 <? V "cpy") (
        IF (V "length" <? BV.cast 64 (V "out_end" - V "op")) (
          "run_n" ::= V "length") (
          "run_n" ::= BV.cast 64 (V "out_end" - V "op")) ;;
        ("ref_end" ::= V "match" + V "run_n" ;;
         "ref_end$b" ::= V "match$b" ;;
         "ref_end$e" ::= V "match$e") ;;
        ("span_end" ::= V "op" + V "run_n" ;;
         "span_end$b" ::= V "op$b" ;;
         "span_end$e" ::= V "op$e") ;;
        IF (V "op" <? V "ref_end") (
          WHILE (V "op" <? V "span_end") (
            (("$a" ::= V "match" + 0 ;;
              ASSERT (V "match$b" <=? V "match" + 0 &&? V "match" + 0 + 1 <=? V "match$e") ;;
              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
             "$v" ::= V "t" ;;
             "$a" ::= V "op" + 0 ;;
             ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 1 <=? V "op$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("op" ::= V "op" + 1 ;;
             "op$b" ::= V "op$b" ;;
             "op$e" ::= V "op$e") ;;
            "match" ::= V "match" + 1 ;;
            "match$b" ::= V "match$b" ;;
            "match$e" ::= V "match$e")) (
          CALL "memcpy" [V "op" + 0, V "op$b", V "op$e", V "match" + 0, V "match$b", V "match$e", V "run_n"]) ;;
        ("op" ::= V "span_end" + 0 ;;
         "op$b" ::= V "span_end$b" ;;
         "op$e" ::= V "span_end$e") ;;
        IF (V "op" ==? V "out_end") ("pc" ::= 4) ("pc" ::= 0)) (
        IF (V "offset" <? 8) (
          ("$v" ::= 0 ;;
           "$a" ::= V "op" + 0 ;;
           ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 4 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          (("$a" ::= V "match" + 0 ;;
            ASSERT (V "match$b" <=? V "match" + 0 &&? V "match" + 0 + 1 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 0 ;;
           ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 1 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          (("$a" ::= V "match" + 1 ;;
            ASSERT (V "match$b" <=? V "match" + 1 &&? V "match" + 1 + 1 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 1 ;;
           ASSERT (V "op$b" <=? V "op" + 1 &&? V "op" + 1 + 1 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          (("$a" ::= V "match" + 2 ;;
            ASSERT (V "match$b" <=? V "match" + 2 &&? V "match" + 2 + 1 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 2 ;;
           ASSERT (V "op$b" <=? V "op" + 2 &&? V "op" + 2 + 1 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          (("$a" ::= V "match" + 3 ;;
            ASSERT (V "match$b" <=? V "match" + 3 &&? V "match" + 3 + 1 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 3 ;;
           ASSERT (V "op$b" <=? V "op" + 3 &&? V "op" + 3 + 1 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$a" ::= G "step_up" + 4 * V "offset" ;;
           ASSERT (G "step_up$b" <=? G "step_up" + 4 * V "offset" &&? G "step_up" + 4 * V "offset" + 4 <=? G "step_up$e") ;;
           "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          ("match" ::= V "match" + V "t" ;;
           "match$b" ::= V "match$b" ;;
           "match$e" ::= V "match$e") ;;
          (("$a" ::= V "match" + 0 ;;
            ASSERT (V "match$b" <=? V "match" + 0 &&? V "match" + 0 + 4 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 4 ;;
           ASSERT (V "op$b" <=? V "op" + 4 &&? V "op" + 4 + 4 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          (("$a" ::= G "step_down" + 4 * V "offset" ;;
            ASSERT (G "step_down$b" <=? G "step_down" + 4 * V "offset" &&? G "step_down" + 4 * V "offset" + 4 <=? G "step_down$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (V "t" >=? 2147483648) ("t" ::= V "t" - 4294967296)) ;;
          "match" ::= V "match" + -V "t" ;;
          "match$b" ::= V "match$b" ;;
          "match$e" ::= V "match$e") (
          (("$a" ::= V "match" + 0 ;;
            ASSERT (V "match$b" <=? V "match" + 0 &&? V "match" + 0 + 8 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 0 ;;
           ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 8 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          "match" ::= V "match" + 8 ;;
          "match$b" ::= V "match$b" ;;
          "match$e" ::= V "match$e") ;;
        ("op" ::= V "op" + 8 ;;
         "op$b" ::= V "op$b" ;;
         "op$e" ::= V "op$e") ;;
        IF (V "out_end" - 12 <? V "cpy") (
          ("out_stop" ::= V "out_end" + -7 ;;
           "out_stop$b" ::= V "out_end$b" ;;
           "out_stop$e" ::= V "out_end$e") ;;
          WHEN (V "out_end" - 5 <? V "cpy") (
            "r" ::= BV.cast 32 (-(V "ip" - V "src")) ;;
            WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
            G "ret_decode_core" ::= V "r" - 1 ;;
            RET) ;;
          WHEN (V "op" <? V "out_stop") (
            CALL "copy_wide8" [V "op" + 0, V "op$b", V "op$e", V "match" + 0, V "match$b", V "match$e", V "out_stop" + 0, V "out_stop$b", V "out_stop$e"] ;;
            ("match" ::= V "match" + (V "out_stop" - V "op") ;;
             "match$b" ::= V "match$b" ;;
             "match$e" ::= V "match$e") ;;
            "op" ::= V "out_stop" + 0 ;;
            "op$b" ::= V "out_stop$b" ;;
            "op$e" ::= V "out_stop$e") ;;
          WHILE (V "op" <? V "cpy") (
            (("$a" ::= V "match" + 0 ;;
              ASSERT (V "match$b" <=? V "match" + 0 &&? V "match" + 0 + 1 <=? V "match$e") ;;
              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
             "$v" ::= V "t" ;;
             "$a" ::= V "op" + 0 ;;
             ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 1 <=? V "op$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("op" ::= V "op" + 1 ;;
             "op$b" ::= V "op$b" ;;
             "op$e" ::= V "op$e") ;;
            "match" ::= V "match" + 1 ;;
            "match$b" ::= V "match$b" ;;
            "match$e" ::= V "match$e")) (
          (("$a" ::= V "match" + 0 ;;
            ASSERT (V "match$b" <=? V "match" + 0 &&? V "match" + 0 + 8 <=? V "match$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           "$v" ::= V "t" ;;
           "$a" ::= V "op" + 0 ;;
           ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 8 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          WHEN (V "length" >? 16) (
            CALL "copy_wide8" [V "op" + 8, V "op$b", V "op$e", V "match" + 8, V "match$b", V "match$e", V "cpy" + 0, V "cpy$b", V "cpy$e"])) ;;
        ("op" ::= V "cpy" + 0 ;;
         "op$b" ::= V "cpy$b" ;;
         "op$e" ::= V "cpy$e") ;;
        "pc" ::= 0))) ;;
  "r" ::= BV.cast 32 (V "op" - V "dst") ;;
  WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
  G "ret_decode_core" ::= V "r" ;;
  RET

def read_run_lenBody : Cmd :=
  "length" ::= 0 ;;
  WHEN (V "check_first" !=? 0 &&? V "in_stop" <=? V "ip") (
    (G "ret_read_run_len_at" ::= V "ip" + 0 ;;
     G "ret_read_run_len_at$b" ::= V "ip$b" ;;
     G "ret_read_run_len_at$e" ::= V "ip$e") ;;
    G "ret_read_run_len" ::= 18446744073709551615 ;;
    RET) ;;
  "s" ::= 255 ;;
  WHILE (V "s" ==? 255) (
    ("$a" ::= V "ip" + 0 ;;
     ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
     "s" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("ip" ::= V "ip" + 1 ;;
     "ip$b" ::= V "ip$b" ;;
     "ip$e" ::= V "ip$e") ;;
    "length" ::= BV.add 64 (V "length") (V "s") ;;
    WHEN (V "in_stop" <? V "ip") (
      (G "ret_read_run_len_at" ::= V "ip" + 0 ;;
       G "ret_read_run_len_at$b" ::= V "ip$b" ;;
       G "ret_read_run_len_at$e" ::= V "ip$e") ;;
      G "ret_read_run_len" ::= 18446744073709551615 ;;
      RET)) ;;
  (G "ret_read_run_len_at" ::= V "ip" + 0 ;;
   G "ret_read_run_len_at$b" ::= V "ip$b" ;;
   G "ret_read_run_len_at$e" ::= V "ip$e") ;;
  G "ret_read_run_len" ::= V "length" ;;
  RET

def copy_wide8Body : Cmd :=
  "dw" ::= 1 ;;
  WHILE (V "dw" ==? 1 ||? V "d" <? V "e") (
    "dw" ::= 0 ;;
    (("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "d" + 0 ;;
     ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("d" ::= V "d" + 8 ;;
     "d$b" ::= V "d$b" ;;
     "d$e" ::= V "d$e") ;;
    "s" ::= V "s" + 8 ;;
    "s$b" ::= V "s$b" ;;
    "s$e" ::= V "s$e")

def copy_wide32Body : Cmd :=
  "dw" ::= 1 ;;
  WHILE (V "dw" ==? 1 ||? V "d" <? V "e") (
    "dw" ::= 0 ;;
    (("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 16 <=? V "s$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))))))))))) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "d" + 0 ;;
     ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 16 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     "mem"⟦V "$a" + 8⟧ ::= BV.cast 8 (V "$v" / 18446744073709551616) ;;
     "mem"⟦V "$a" + 9⟧ ::= BV.cast 8 (V "$v" / 4722366482869645213696) ;;
     "mem"⟦V "$a" + 10⟧ ::= BV.cast 8 (V "$v" / 1208925819614629174706176) ;;
     "mem"⟦V "$a" + 11⟧ ::= BV.cast 8 (V "$v" / 309485009821345068724781056) ;;
     "mem"⟦V "$a" + 12⟧ ::= BV.cast 8 (V "$v" / 79228162514264337593543950336) ;;
     "mem"⟦V "$a" + 13⟧ ::= BV.cast 8 (V "$v" / 20282409603651670423947251286016) ;;
     "mem"⟦V "$a" + 14⟧ ::= BV.cast 8 (V "$v" / 5192296858534827628530496329220096) ;;
     "mem"⟦V "$a" + 15⟧ ::= BV.cast 8 (V "$v" / 1329227995784915872903807060280344576) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 16 ;;
      ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 16 <=? V "s$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))))))))))) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "d" + 16 ;;
     ASSERT (V "d$b" <=? V "d" + 16 &&? V "d" + 16 + 16 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     "mem"⟦V "$a" + 8⟧ ::= BV.cast 8 (V "$v" / 18446744073709551616) ;;
     "mem"⟦V "$a" + 9⟧ ::= BV.cast 8 (V "$v" / 4722366482869645213696) ;;
     "mem"⟦V "$a" + 10⟧ ::= BV.cast 8 (V "$v" / 1208925819614629174706176) ;;
     "mem"⟦V "$a" + 11⟧ ::= BV.cast 8 (V "$v" / 309485009821345068724781056) ;;
     "mem"⟦V "$a" + 12⟧ ::= BV.cast 8 (V "$v" / 79228162514264337593543950336) ;;
     "mem"⟦V "$a" + 13⟧ ::= BV.cast 8 (V "$v" / 20282409603651670423947251286016) ;;
     "mem"⟦V "$a" + 14⟧ ::= BV.cast 8 (V "$v" / 5192296858534827628530496329220096) ;;
     "mem"⟦V "$a" + 15⟧ ::= BV.cast 8 (V "$v" / 1329227995784915872903807060280344576) ;;
     SKIP) ;;
    ("d" ::= V "d" + 32 ;;
     "d$b" ::= V "d$b" ;;
     "d$e" ::= V "d$e") ;;
    "s" ::= V "s" + 32 ;;
    "s$b" ::= V "s$b" ;;
    "s$e" ::= V "s$e")

def echo_copy_baseBody : Cmd :=
  IF (V "offset" <? 8) (
    ("$v" ::= 0 ;;
     "$a" ::= V "to" + 0 ;;
     ASSERT (V "to$b" <=? V "to" + 0 &&? V "to" + 0 + 4 <=? V "to$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    (("$a" ::= V "from" + 0 ;;
      ASSERT (V "from$b" <=? V "from" + 0 &&? V "from" + 0 + 1 <=? V "from$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "to" + 0 ;;
     ASSERT (V "to$b" <=? V "to" + 0 &&? V "to" + 0 + 1 <=? V "to$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "from" + 1 ;;
      ASSERT (V "from$b" <=? V "from" + 1 &&? V "from" + 1 + 1 <=? V "from$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "to" + 1 ;;
     ASSERT (V "to$b" <=? V "to" + 1 &&? V "to" + 1 + 1 <=? V "to$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "from" + 2 ;;
      ASSERT (V "from$b" <=? V "from" + 2 &&? V "from" + 2 + 1 <=? V "from$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "to" + 2 ;;
     ASSERT (V "to$b" <=? V "to" + 2 &&? V "to" + 2 + 1 <=? V "to$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "from" + 3 ;;
      ASSERT (V "from$b" <=? V "from" + 3 &&? V "from" + 3 + 1 <=? V "from$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "to" + 3 ;;
     ASSERT (V "to$b" <=? V "to" + 3 &&? V "to" + 3 + 1 <=? V "to$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$a" ::= G "step_up" + 4 * V "offset" ;;
     ASSERT (G "step_up$b" <=? G "step_up" + 4 * V "offset" &&? G "step_up" + 4 * V "offset" + 4 <=? G "step_up$e") ;;
     "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("from" ::= V "from" + V "u" ;;
     "from$b" ::= V "from$b" ;;
     "from$e" ::= V "from$e") ;;
    (("$a" ::= V "from" + 0 ;;
      ASSERT (V "from$b" <=? V "from" + 0 &&? V "from" + 0 + 4 <=? V "from$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "to" + 4 ;;
     ASSERT (V "to$b" <=? V "to" + 4 &&? V "to" + 4 + 4 <=? V "to$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    (("$a" ::= G "step_down" + 4 * V "offset" ;;
      ASSERT (G "step_down$b" <=? G "step_down" + 4 * V "offset" &&? G "step_down" + 4 * V "offset" + 4 <=? G "step_down$e") ;;
      "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
    ("from" ::= V "from" + -V "u" ;;
     "from$b" ::= V "from$b" ;;
     "from$e" ::= V "from$e") ;;
    "to" ::= V "to" + 8 ;;
    "to$b" ::= V "to$b" ;;
    "to$e" ::= V "to$e") (
    (("$a" ::= V "from" + 0 ;;
      ASSERT (V "from$b" <=? V "from" + 0 &&? V "from" + 0 + 8 <=? V "from$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "to" + 0 ;;
     ASSERT (V "to$b" <=? V "to" + 0 &&? V "to" + 0 + 8 <=? V "to$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("to" ::= V "to" + 8 ;;
     "to$b" ::= V "to$b" ;;
     "to$e" ::= V "to$e") ;;
    "from" ::= V "from" + 8 ;;
    "from$b" ::= V "from$b" ;;
    "from$e" ::= V "from$e") ;;
  CALL "copy_wide8" [V "to" + 0, V "to$b", V "to$e", V "from" + 0, V "from$b", V "from$e", V "to_end" + 0, V "to_end$b", V "to_end$e"]

def echo_copyBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("v" ::= G "ret_alloca" + 0 ;;
    "v$b" ::= G "ret_alloca$b" ;;
    "v$e" ::= G "ret_alloca$e") ;;
   IF (V "offset" ==? 1) (
     ("$a" ::= V "from" + 0 ;;
      ASSERT (V "from$b" <=? V "from" + 0 &&? V "from" + 0 + 1 <=? V "from$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "memset" [V "v" + 0, V "v$b", V "v$e", V "c", 8]) (
     IF (V "offset" ==? 2) (
       (("$a" ::= V "from" + 0 ;;
         ASSERT (V "from$b" <=? V "from" + 0 &&? V "from" + 0 + 2 <=? V "from$e") ;;
         "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        "$v" ::= V "t" ;;
        "$a" ::= V "v" + 0 ;;
        ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 2 <=? V "v$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        SKIP) ;;
       (("$a" ::= V "from" + 0 ;;
         ASSERT (V "from$b" <=? V "from" + 0 &&? V "from" + 0 + 2 <=? V "from$e") ;;
         "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        "$v" ::= V "t" ;;
        "$a" ::= V "v" + 2 ;;
        ASSERT (V "v$b" <=? V "v" + 2 &&? V "v" + 2 + 2 <=? V "v$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        SKIP) ;;
       ("$a" ::= V "v" + 0 ;;
        ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 4 <=? V "v$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "$v" ::= V "t" ;;
       "$a" ::= V "v" + 4 ;;
       ASSERT (V "v$b" <=? V "v" + 4 &&? V "v" + 4 + 4 <=? V "v$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) (
       IF (V "offset" ==? 4) (
         (("$a" ::= V "from" + 0 ;;
           ASSERT (V "from$b" <=? V "from" + 0 &&? V "from" + 0 + 4 <=? V "from$e") ;;
           "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          "$v" ::= V "t" ;;
          "$a" ::= V "v" + 0 ;;
          ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 4 <=? V "v$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
         ("$a" ::= V "from" + 0 ;;
          ASSERT (V "from$b" <=? V "from" + 0 &&? V "from" + 0 + 4 <=? V "from$e") ;;
          "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         "$v" ::= V "t" ;;
         "$a" ::= V "v" + 4 ;;
         ASSERT (V "v$b" <=? V "v" + 4 &&? V "v" + 4 + 4 <=? V "v$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) (
         CALL "echo_copy_base" [V "to" + 0, V "to$b", V "to$e", V "from" + 0, V "from$b", V "from$e", V "to_end" + 0, V "to_end$b", V "to_end$e", V "offset"] ;;
         G "stk_top" ::= V "$sp" ;;
         RET))) ;;
   (("$a" ::= V "v" + 0 ;;
     ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 8 <=? V "v$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "$v" ::= V "t" ;;
    "$a" ::= V "to" + 0 ;;
    ASSERT (V "to$b" <=? V "to" + 0 &&? V "to" + 0 + 8 <=? V "to$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("to" ::= V "to" + 8 ;;
    "to$b" ::= V "to$b" ;;
    "to$e" ::= V "to$e") ;;
   WHILE (V "to" <? V "to_end") (
     (("$a" ::= V "v" + 0 ;;
       ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 8 <=? V "v$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "$v" ::= V "t" ;;
      "$a" ::= V "to" + 0 ;;
      ASSERT (V "to$b" <=? V "to" + 0 &&? V "to" + 0 + 8 <=? V "to$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     "to" ::= V "to" + 8 ;;
     "to$b" ::= V "to$b" ;;
     "to$e" ::= V "to$e")) ;;
  G "stk_top" ::= V "$sp"

/-- A block decoder that decodes a prefix of the output, up to a target that is
the first input byte, into a buffer of that size. The harness:
`harnessCapped true`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_decode_core" : GVar), ("ret_decode_into" : GVar), ("ret_decode_prefix" : GVar), ("ret_read_run_len" : GVar), ("ret_read_run_len_at" : GVar), ("ret_read_run_len_at$b" : GVar), ("ret_read_run_len_at$e" : GVar), ("step_up" : GVar), ("step_up$b" : GVar), ("step_up$e" : GVar), ("step_down" : GVar), ("step_down$b" : GVar), ("step_down$e" : GVar), ("h_dst" : GVar), ("h_dst$b" : GVar), ("h_dst$e" : GVar), ("h_r" : GVar), ("h_cap" : GVar), ("h_short" : GVar)]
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
    (("decode_prefix", proc ["src", "src$b", "src$e", "dst", "dst$b", "dst$e", "comp_bytes", "want", "room"] ["$a", "$v"] decode_prefixBody) : PName × Proc),
    (("decode_core", proc ["src", "src$b", "src$e", "dst", "dst$b", "dst$e", "src_bytes", "dst_bytes"] [("ip" : Var), ("ip$b" : Var), ("ip$e" : Var), ("in_end" : Var), ("in_end$b" : Var), ("in_end$e" : Var), ("op" : Var), ("op$b" : Var), ("op$e" : Var), ("out_end" : Var), ("out_end$b" : Var), ("out_end$e" : Var), ("cpy" : Var), ("cpy$b" : Var), ("cpy$e" : Var), ("fast_in_end" : Var), ("fast_in_end$b" : Var), ("fast_in_end$e" : Var), ("fast_out_end" : Var), ("fast_out_end$b" : Var), ("fast_out_end$e" : Var), ("match" : Var), ("match$b" : Var), ("match$e" : Var), ("ref_end" : Var), ("ref_end$b" : Var), ("ref_end$e" : Var), ("span_end" : Var), ("span_end$b" : Var), ("span_end$e" : Var), ("out_stop" : Var), ("out_stop$b" : Var), ("out_stop$e" : Var), ("offset" : Var), ("token" : Var), ("length" : Var), ("addl" : Var), ("pc" : Var), ("t" : Var), ("c" : Var), ("run_n" : Var), ("r" : Var), ("$a" : Var), ("$v" : Var)] decode_coreBody) : PName × Proc),
    (("read_run_len", proc ["ip", "ip$b", "ip$e", "in_stop", "in_stop$b", "in_stop$e", "check_first"] ["s", "length", "$a", "$v"] read_run_lenBody) : PName × Proc),
    (("copy_wide8", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "e", "e$b", "e$e"] ["t", "dw", "$a", "$v"] copy_wide8Body) : PName × Proc),
    (("copy_wide32", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "e", "e$b", "e$e"] ["t", "dw", "$a", "$v"] copy_wide32Body) : PName × Proc),
    (("echo_copy_base", proc ["to", "to$b", "to$e", "from", "from$b", "from$e", "to_end", "to_end$b", "to_end$e", "offset"] ["t", "u", "$a", "$v"] echo_copy_baseBody) : PName × Proc),
    (("echo_copy", proc ["to", "to$b", "to$e", "from", "from$b", "from$e", "to_end", "to_end$b", "to_end$e", "offset"] ["t", "c", "v", "v$b", "v$e", "$a", "$v", "$sp"] echo_copyBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T032
