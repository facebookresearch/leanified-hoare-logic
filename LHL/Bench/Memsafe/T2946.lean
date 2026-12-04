/-
  memsafe benchmark `memsafe_2946`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T2946Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND NCSA
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T2946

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
  G "h_p" ::= 0 ;;
  IF (G "h_p" <? G "$n") (
    ("$a" ::= G "$in" + G "h_p" ;;
     ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
     G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_p" ::= G "h_p" + 1) (
    G "h_b" ::= 0) ;;
  G "h_m" ::= G "h_b" % 12 + 1 ;;
  CALL "calloc" [G "h_m", 94] ;;
  (G "h_q1" ::= G "ret_calloc" + 0 ;;
   G "h_q1$b" ::= G "ret_calloc$b" ;;
   G "h_q1$e" ::= G "ret_calloc$e") ;;
  G "h_t" ::= 0 ;;
  G "h_i" ::= 0 ;;
  WHILE (G "h_i" <? G "h_m") (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_t" ::= G "h_t" + G "h_b" % 8 ;;
    WHEN (G "h_i" ==? 0) (G "h_t" ::= G "h_t" + 1) ;;
    ("$v" ::= G "h_t" ;;
     "$a" ::= G "h_q1" + 94 * G "h_i" ;;
     ASSERT (G "h_q1$b" <=? G "h_q1" + 94 * G "h_i" &&? G "h_q1" + 94 * G "h_i" + 2 <=? G "h_q1$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 1000 + G "h_t" ;;
     "$a" ::= G "h_q1" + (94 * G "h_i" + 2) ;;
     ASSERT (G "h_q1$b" <=? G "h_q1" + (94 * G "h_i" + 2) &&? G "h_q1" + (94 * G "h_i" + 2) + 2 <=? G "h_q1$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    G "h_i" ::= G "h_i" + 1) ;;
  G "h_i" ::= 0 ;;
  WHILE (G "h_i" <? G "h_m") (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_k" ::= G "h_b" % 6 ;;
    G "h_c" ::= 0 ;;
    WHILE (G "h_c" <? G "h_k") (
      IF (G "h_p" <? G "$n") (
        ("$a" ::= G "$in" + G "h_p" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
         G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_p" ::= G "h_p" + 1) (
        G "h_b" ::= 0) ;;
      ("$v" ::= G "h_b" + 1 ;;
       "$a" ::= G "h_q1" + (94 * G "h_i" + 4 + 2 * G "h_c") ;;
       ASSERT (G "h_q1$b" <=? G "h_q1" + (94 * G "h_i" + 4 + 2 * G "h_c") &&? G "h_q1" + (94 * G "h_i" + 4 + 2 * G "h_c") + 2 <=? G "h_q1$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      G "h_c" ::= G "h_c" + 1) ;;
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_k" ::= G "h_b" % 6 ;;
    G "h_c" ::= 0 ;;
    WHILE (G "h_c" <? G "h_k") (
      IF (G "h_p" <? G "$n") (
        ("$a" ::= G "$in" + G "h_p" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
         G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_p" ::= G "h_p" + 1) (
        G "h_b" ::= 0) ;;
      ("$v" ::= G "h_b" + 1 ;;
       "$a" ::= G "h_q1" + (94 * G "h_i" + 44 + 2 * G "h_c") ;;
       ASSERT (G "h_q1$b" <=? G "h_q1" + (94 * G "h_i" + 44 + 2 * G "h_c") &&? G "h_q1" + (94 * G "h_i" + 44 + 2 * G "h_c") + 2 <=? G "h_q1$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      G "h_c" ::= G "h_c" + 1) ;;
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_k" ::= G "h_b" % 3 ;;
    G "h_c" ::= 0 ;;
    WHILE (G "h_c" <? G "h_k") (
      IF (G "h_p" <? G "$n") (
        ("$a" ::= G "$in" + G "h_p" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
         G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_p" ::= G "h_p" + 1) (
        G "h_b" ::= 0) ;;
      ("$v" ::= G "h_b" + 1 ;;
       "$a" ::= G "h_q1" + (94 * G "h_i" + 84 + G "h_c") ;;
       ASSERT (G "h_q1$b" <=? G "h_q1" + (94 * G "h_i" + 84 + G "h_c") &&? G "h_q1" + (94 * G "h_i" + 84 + G "h_c") + 1 <=? G "h_q1$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "h_c" ::= G "h_c" + 1) ;;
    G "h_i" ::= G "h_i" + 1) ;;
  CALL "malloc" [960] ;;
  (G "h_r" ::= G "ret_malloc" + 0 ;;
   G "h_r$b" ::= G "ret_malloc$b" ;;
   G "h_r$e" ::= G "ret_malloc$e") ;;
  CALL "rec_reset" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
  (CALL "calloc" [1, 248] ;;
   (G "h_o" ::= G "ret_calloc" + 0 ;;
    G "h_o$b" ::= G "ret_calloc$b" ;;
    G "h_o$e" ::= G "ret_calloc$e") ;;
   WHEN (1 ==? 1) (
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
  CALL "memset" [G "h_x" + 0, G "h_x$b", G "h_x$e", 0, 1864] ;;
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
  G "h_t" ::= 0 ;;
  WHILE (G "h_p" <? G "$n") (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    WHEN (G "h_t" % 3 ==? 0) (CALL "memset" [G "h_x" + 0, G "h_x$b", G "h_x$e", 0, 1864]) ;;
    G "h_t" ::= G "h_t" + 1 ;;
    CALL "rec_set_code" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_b" % G "h_m"] ;;
    CALL "wr_add" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_b"] ;;
    CALL "rd_copy" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
    CALL "wr_copy" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
    CALL "grp_copy" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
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
      G "h_i" ::= G "h_i" + 1))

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

def wr_addBody : Cmd :=
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "x" ==? 0) RET ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "x" + 42 ;;
   "$v" ::= 40 ;;
   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
   "l" ::= V "$a" ;;
   "l$b" ::= V "$a" ;;
   "l$e" ::= V "$a" + V "$v") ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 20) (
    (("$a" ::= V "r" + 784 ;;
      ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
      "o" ::= A "mem" (V "$a") ;;
      "o$b" ::= A "mbase" (V "$a") ;;
      "o$e" ::= A "mend" (V "$a")) ;;
     "$a" ::= V "o" + 240 ;;
     ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
     "x" ::= A "mem" (V "$a") ;;
     "x$b" ::= A "mbase" (V "$a") ;;
     "x$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "x" + 82 ;;
     ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "i" ==? V "c") (
      ("$v" ::= V "v" ;;
       "$a" ::= V "l" + 2 * V "i" ;;
       ASSERT (V "l$b" <=? V "l" + 2 * V "i" &&? V "l" + 2 * V "i" + 2 <=? V "l$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      (("$a" ::= V "r" + 784 ;;
        ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
        "o" ::= A "mem" (V "$a") ;;
        "o$b" ::= A "mbase" (V "$a") ;;
        "o$e" ::= A "mend" (V "$a")) ;;
       "$a" ::= V "o" + 240 ;;
       ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
       "x" ::= A "mem" (V "$a") ;;
       "x$b" ::= A "mbase" (V "$a") ;;
       "x$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "x" + 82 ;;
       ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= BV.add 8 (V "c") 1 ;;
       "$a" ::= V "x" + 82 ;;
       ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      RET) ;;
    ("$a" ::= V "l" + 2 * V "i" ;;
     ASSERT (V "l$b" <=? V "l" + 2 * V "i" &&? V "l" + 2 * V "i" + 2 <=? V "l$e") ;;
     "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "w" ==? V "v") RET ;;
    "i" ::= V "i" + 1)

def rd_copyBody : Cmd :=
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "x" ==? 0) RET ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
  "op" ::= G "ret_rec_code" ;;
  "i" ::= 0 ;;
  ("$a" ::= V "m" + (94 * V "op" + 4) ;;
   "$v" ::= 40 ;;
   ASSERT (V "$v" >=? 0 &&? V "m$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "m$e") ;;
   "e" ::= V "$a" ;;
   "e$b" ::= V "$a" ;;
   "e$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "e" + 2 * V "i" ;;
   ASSERT (V "e$b" <=? V "e" + 2 * V "i" &&? V "e" + 2 * V "i" + 2 <=? V "e$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHILE (V "v" !=? 0) (
    ("$a" ::= V "x" + 40 ;;
     ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (40 / 2 <=? V "i" ||? 40 / 2 <=? V "c") RET ;;
    ("$a" ::= V "x" + 40 ;;
     ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= BV.add 8 (V "c") 1 ;;
     "$a" ::= V "x" + 40 ;;
     ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$a" ::= V "x" + 0 ;;
     "$v" ::= 40 ;;
     ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$v" ::= V "v" ;;
     "$a" ::= V "q" + 2 * V "c" ;;
     ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    "i" ::= BV.add 32 (V "i") 1 ;;
    ("$a" ::= V "m" + (94 * V "op" + 4) ;;
     "$v" ::= 40 ;;
     ASSERT (V "$v" >=? 0 &&? V "m$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "m$e") ;;
     "e" ::= V "$a" ;;
     "e$b" ::= V "$a" ;;
     "e$e" ::= V "$a" + V "$v") ;;
    "$a" ::= V "e" + 2 * V "i" ;;
    ASSERT (V "e$b" <=? V "e" + 2 * V "i" &&? V "e" + 2 * V "i" + 2 <=? V "e$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0))

def wr_copyBody : Cmd :=
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "x" ==? 0) RET ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
  "op" ::= G "ret_rec_code" ;;
  "i" ::= 0 ;;
  ("$a" ::= V "m" + (94 * V "op" + 44) ;;
   "$v" ::= 40 ;;
   ASSERT (V "$v" >=? 0 &&? V "m$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "m$e") ;;
   "e" ::= V "$a" ;;
   "e$b" ::= V "$a" ;;
   "e$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "e" + 2 * V "i" ;;
   ASSERT (V "e$b" <=? V "e" + 2 * V "i" &&? V "e" + 2 * V "i" + 2 <=? V "e$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHILE (V "v" !=? 0) (
    ("$a" ::= V "x" + 82 ;;
     ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (40 / 2 <=? V "i" ||? 40 / 2 <=? V "c") RET ;;
    ("$a" ::= V "x" + 82 ;;
     ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= BV.add 8 (V "c") 1 ;;
     "$a" ::= V "x" + 82 ;;
     ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$a" ::= V "x" + 42 ;;
     "$v" ::= 40 ;;
     ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$v" ::= V "v" ;;
     "$a" ::= V "q" + 2 * V "c" ;;
     ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    "i" ::= BV.add 32 (V "i") 1 ;;
    ("$a" ::= V "m" + (94 * V "op" + 44) ;;
     "$v" ::= 40 ;;
     ASSERT (V "$v" >=? 0 &&? V "m$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "m$e") ;;
     "e" ::= V "$a" ;;
     "e$b" ::= V "$a" ;;
     "e$e" ::= V "$a" + V "$v") ;;
    "$a" ::= V "e" + 2 * V "i" ;;
    ASSERT (V "e$b" <=? V "e" + 2 * V "i" &&? V "e" + 2 * V "i" + 2 <=? V "e$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0))

def grp_copyBody : Cmd :=
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "x" ==? 0) RET ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
  "op" ::= G "ret_rec_code" ;;
  "i" ::= 0 ;;
  ("$a" ::= V "m" + (94 * V "op" + 84) ;;
   "$v" ::= 8 ;;
   ASSERT (V "$v" >=? 0 &&? V "m$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "m$e") ;;
   "e" ::= V "$a" ;;
   "e$b" ::= V "$a" ;;
   "e$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "e" + 1 * V "i" ;;
   ASSERT (V "e$b" <=? V "e" + 1 * V "i" &&? V "e" + 1 * V "i" + 1 <=? V "e$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "v" !=? 0) (
    ("$a" ::= V "x" + 91 ;;
     ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BExpr.ff ||? 8 / 1 <=? V "c") RET ;;
    ("$a" ::= V "x" + 91 ;;
     ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= BV.add 8 (V "c") 1 ;;
     "$a" ::= V "x" + 91 ;;
     ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$a" ::= V "x" + 83 ;;
     "$v" ::= 8 ;;
     ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$v" ::= V "v" ;;
     "$a" ::= V "q" + 1 * V "c" ;;
     ASSERT (V "q$b" <=? V "q" + 1 * V "c" &&? V "q" + 1 * V "c" + 1 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "i" ::= BV.add 32 (V "i") 1 ;;
    ("$a" ::= V "m" + (94 * V "op" + 84) ;;
     "$v" ::= 8 ;;
     ASSERT (V "$v" >=? 0 &&? V "m$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "m$e") ;;
     "e" ::= V "$a" ;;
     "e$b" ::= V "$a" ;;
     "e$e" ::= V "$a" + V "$v") ;;
    "$a" ::= V "e" + 1 * V "i" ;;
    ASSERT (V "e$b" <=? V "e" + 1 * V "i" &&? V "e" + 1 * V "i" + 1 <=? V "e$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * 0)

/-- Implicit registers and groups from an instruction map into a detail
record: an instruction map of `in[0] % 12 + 1` entries, their ids the running
sums of the next bytes modulo 8 (the first at least 1), their public ids
`1000 + id`; per entry, from the next bytes, at most
5 implicit read registers, 5 written registers and 2 groups (a count, then
the values plus one), so a zero ends every list. Per remaining byte `q`,
with the record's private code `q % m`: register `q` added to the written
registers unless there, then the entry's lists appended, into a detail
record cleared every third query. The harness logs the detail record's
lists after each query. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_nl" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar), ("h_n" : GVar), ("h_i" : GVar), ("h_k" : GVar), ("h_v" : GVar), ("h_empty" : GVar), ("h_h" : GVar), ("h_h$b" : GVar), ("h_h$e" : GVar), ("h_o" : GVar), ("h_o$b" : GVar), ("h_o$e" : GVar), ("h_x" : GVar), ("h_x$b" : GVar), ("h_x$e" : GVar), ("h_r" : GVar), ("h_r$b" : GVar), ("h_r$e" : GVar), ("h_off" : GVar), ("h_cnt" : GVar), ("h_go" : GVar), ("h_s" : GVar), ("h_sel" : GVar), ("h_det" : GVar), ("h_mode" : GVar), ("h_sz" : GVar), ("h_sz$b" : GVar), ("h_sz$e" : GVar), ("h_ss" : GVar), ("h_ss$b" : GVar), ("h_ss$e" : GVar), ("ret_rec_code" : GVar), ("ret_rec_pub" : GVar), ("ret_rec_nargs" : GVar), ("ret_arg_used" : GVar), ("ret_arg_is_r" : GVar), ("ret_arg_is_k" : GVar), ("ret_arg_r" : GVar), ("ret_arg_k" : GVar), ("ret_rec_arg" : GVar), ("ret_rec_arg$b" : GVar), ("ret_rec_arg$e" : GVar), ("ret_spare_r" : GVar), ("ret_spare_r$b" : GVar), ("ret_spare_r$e" : GVar), ("ret_spare_k" : GVar), ("ret_spare_k$b" : GVar), ("ret_spare_k$e" : GVar), ("ret_name_of" : GVar), ("ret_name_of$b" : GVar), ("ret_name_of$e" : GVar), ("f_room" : GVar), ("f_cnt" : GVar), ("f_dst" : GVar), ("f_dst$b" : GVar), ("f_dst$e" : GVar), ("ret_count16" : GVar), ("ret_count8" : GVar), ("ret_has8" : GVar), ("ret_has16" : GVar), ("ret_enc_find" : GVar), ("ret_in_word" : GVar), ("ret_in_half" : GVar), ("ret_map_find" : GVar), ("ret_pos_of" : GVar), ("ret_zs_cmp" : GVar), ("ret_id_of" : GVar), ("ret_arg_tied" : GVar), ("ret_arg_ties" : GVar), ("ret_op_kind" : GVar), ("ret_op_access" : GVar), ("ret_od_cond" : GVar), ("ret_od_opt" : GVar), ("ret_od_tied" : GVar), ("ret_od_rule" : GVar), ("ret_rec_has_cond" : GVar), ("ret_dl_val" : GVar), ("ret_dl_step" : GVar), ("ret_dl_live" : GVar), ("ret_cls_has" : GVar), ("ret_sub_of" : GVar), ("ret_super_of" : GVar), ("ret_str_dup" : GVar), ("ret_str_dup$b" : GVar), ("ret_str_dup$e" : GVar), ("ret_ids_table" : GVar), ("ret_ids_table$b" : GVar), ("ret_ids_table$e" : GVar), ("ret_cls_at" : GVar), ("ret_cls_at$b" : GVar), ("ret_cls_at$e" : GVar), ("h_p" : GVar), ("h_b" : GVar), ("h_a" : GVar), ("h_c" : GVar), ("h_t" : GVar), ("h_u" : GVar), ("h_w" : GVar), ("h_m" : GVar), ("h_d" : GVar), ("h_q1" : GVar), ("h_q1$b" : GVar), ("h_q1$e" : GVar), ("h_q2" : GVar), ("h_q2$b" : GVar), ("h_q2$e" : GVar), ("h_q3" : GVar), ("h_q3$b" : GVar), ("h_q3$e" : GVar), ("h_q4" : GVar), ("h_q4$b" : GVar), ("h_q4$e" : GVar), ("h_q5" : GVar), ("h_q5$b" : GVar), ("h_q5$e" : GVar)]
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
    (("rec_set_code", proc ["r", "r$b", "r$e", "v"] ["$a", "$v"] rec_set_codeBody) : PName × Proc),
    (("rec_code", proc ["r", "r$b", "r$e"] ["v", "$a", "$v"] rec_codeBody) : PName × Proc),
    (("wr_add", proc ["r", "r$b", "r$e", "v"] ["i", "c", "w", "o", "o$b", "o$e", "x", "x$b", "x$e", "l", "l$b", "l$e", "$a", "$v"] wr_addBody) : PName × Proc),
    (("rd_copy", proc ["r", "r$b", "r$e", "m", "m$b", "m$e"] [("op" : Var), ("i" : Var), ("v" : Var), ("c" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("$a" : Var), ("$v" : Var)] rd_copyBody) : PName × Proc),
    (("wr_copy", proc ["r", "r$b", "r$e", "m", "m$b", "m$e"] [("op" : Var), ("i" : Var), ("v" : Var), ("c" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("$a" : Var), ("$v" : Var)] wr_copyBody) : PName × Proc),
    (("grp_copy", proc ["r", "r$b", "r$e", "m", "m$b", "m$e"] [("op" : Var), ("i" : Var), ("v" : Var), ("c" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("$a" : Var), ("$v" : Var)] grp_copyBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T2946
