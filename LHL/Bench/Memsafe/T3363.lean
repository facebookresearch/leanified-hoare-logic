/-
  memsafe benchmark `memsafe_3363`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T3363Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND NCSA
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T3363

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
  G "h_m" ::= G "h_b" % 8 + 1 ;;
  IF (G "h_p" <? G "$n") (
    ("$a" ::= G "$in" + G "h_p" ;;
     ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
     G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_p" ::= G "h_p" + 1) (
    G "h_b" ::= 0) ;;
  G "h_k" ::= G "h_b" % 24 + 1 ;;
  CALL "malloc" [(G "h_k" + 1) * 2] ;;
  (G "h_q1" ::= G "ret_malloc" + 0 ;;
   G "h_q1$b" ::= G "ret_malloc$b" ;;
   G "h_q1$e" ::= G "ret_malloc$e") ;;
  G "h_i" ::= 0 ;;
  WHILE (G "h_i" <? G "h_k") (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    ("$v" ::= BV.cast 16 (G "h_b" % 7 - 3) ;;
     "$a" ::= G "h_q1" + 2 * G "h_i" ;;
     ASSERT (G "h_q1$b" <=? G "h_q1" + 2 * G "h_i" &&? G "h_q1" + 2 * G "h_i" + 2 <=? G "h_q1$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    G "h_i" ::= G "h_i" + 1) ;;
  ("$v" ::= 0 ;;
   "$a" ::= G "h_q1" + 2 * G "h_k" ;;
   ASSERT (G "h_q1$b" <=? G "h_q1" + 2 * G "h_k" &&? G "h_q1" + 2 * G "h_k" + 2 <=? G "h_q1$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  CALL "malloc" [(G "h_k" + 8) * 2] ;;
  (G "h_q2" ::= G "ret_malloc" + 0 ;;
   G "h_q2$b" ::= G "ret_malloc$b" ;;
   G "h_q2$e" ::= G "ret_malloc$e") ;;
  G "h_i" ::= 0 ;;
  WHILE (G "h_i" <? G "h_k" + 8) (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    ("$v" ::= G "h_b" % 4 ;;
     "$a" ::= G "h_q2" + 2 * G "h_i" ;;
     ASSERT (G "h_q2$b" <=? G "h_q2" + 2 * G "h_i" &&? G "h_q2" + 2 * G "h_i" + 2 <=? G "h_q2$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    G "h_i" ::= G "h_i" + 1) ;;
  CALL "malloc" [48] ;;
  (G "h_q3" ::= G "ret_malloc" + 0 ;;
   G "h_q3$b" ::= G "ret_malloc$b" ;;
   G "h_q3$e" ::= G "ret_malloc$e") ;;
  G "h_i" ::= 0 ;;
  WHILE (G "h_i" <? 2) (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_c" ::= G "h_b" % 3 + 1 ;;
    CALL "malloc" [G "h_c"] ;;
    (G "h_q4" ::= G "ret_malloc" + 0 ;;
     G "h_q4$b" ::= G "ret_malloc$b" ;;
     G "h_q4$e" ::= G "ret_malloc$e") ;;
    G "h_t" ::= 0 ;;
    WHILE (G "h_t" <? G "h_c") (
      IF (G "h_p" <? G "$n") (
        ("$a" ::= G "$in" + G "h_p" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
         G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_p" ::= G "h_p" + 1) (
        G "h_b" ::= 0) ;;
      ("$v" ::= G "h_b" ;;
       "$a" ::= G "h_q4" + G "h_t" ;;
       ASSERT (G "h_q4$b" <=? G "h_q4" + G "h_t" &&? G "h_q4" + G "h_t" + 1 <=? G "h_q4$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "h_t" ::= G "h_t" + 1) ;;
    (G "h_q5" ::= 0 ;;
     G "h_q5$b" ::= 0 ;;
     G "h_q5$e" ::= 0) ;;
    ("$v" ::= G "h_q5" ;;
     "$a" ::= G "h_q3" + 24 * G "h_i" ;;
     ASSERT (G "h_q3$b" <=? G "h_q3" + 24 * G "h_i" &&? G "h_q3" + 24 * G "h_i" + 8 <=? G "h_q3$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "h_q5$b" ;;
     "mend"⟦V "$a"⟧ ::= G "h_q5$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= G "h_q4" ;;
     "$a" ::= G "h_q3" + (24 * G "h_i" + 8) ;;
     ASSERT (G "h_q3$b" <=? G "h_q3" + (24 * G "h_i" + 8) &&? G "h_q3" + (24 * G "h_i" + 8) + 8 <=? G "h_q3$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "h_q4$b" ;;
     "mend"⟦V "$a"⟧ ::= G "h_q4$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= G "h_c" ;;
     "$a" ::= G "h_q3" + (24 * G "h_i" + 16) ;;
     ASSERT (G "h_q3$b" <=? G "h_q3" + (24 * G "h_i" + 16) &&? G "h_q3" + (24 * G "h_i" + 16) + 2 <=? G "h_q3$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    G "h_i" ::= G "h_i" + 1) ;;
  CALL "calloc" [G "h_m", 24] ;;
  (G "h_q4" ::= G "ret_calloc" + 0 ;;
   G "h_q4$b" ::= G "ret_calloc$b" ;;
   G "h_q4$e" ::= G "ret_calloc$e") ;;
  G "h_i" ::= 0 ;;
  WHILE (G "h_i" <? G "h_m") (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    ("$v" ::= G "h_b" % (G "h_k" + 1) ;;
     "$a" ::= G "h_q4" + (24 * G "h_i" + 4) ;;
     ASSERT (G "h_q4$b" <=? G "h_q4" + (24 * G "h_i" + 4) &&? G "h_q4" + (24 * G "h_i" + 4) + 4 <=? G "h_q4$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    ("$v" ::= G "h_b" % (G "h_k" + 1) ;;
     "$a" ::= G "h_q4" + (24 * G "h_i" + 8) ;;
     ASSERT (G "h_q4$b" <=? G "h_q4" + (24 * G "h_i" + 8) &&? G "h_q4" + (24 * G "h_i" + 8) + 4 <=? G "h_q4$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    ("$v" ::= G "h_b" % 8 ;;
     "$a" ::= G "h_q4" + (24 * G "h_i" + 12) ;;
     ASSERT (G "h_q4$b" <=? G "h_q4" + (24 * G "h_i" + 12) &&? G "h_q4" + (24 * G "h_i" + 12) + 4 <=? G "h_q4$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "h_i" ::= G "h_i" + 1) ;;
  CALL "malloc" [88] ;;
  (G "h_q5" ::= G "ret_malloc" + 0 ;;
   G "h_q5$b" ::= G "ret_malloc$b" ;;
   G "h_q5$e" ::= G "ret_malloc$e") ;;
  CALL "rg_init" [(G "h_q5" + 0 : Expr), (G "h_q5$b" : Expr), (G "h_q5$e" : Expr), (G "h_q4" + 0 : Expr), (G "h_q4$b" : Expr), (G "h_q4$e" : Expr), (G "h_m" : Expr), (0 : Expr), (0 : Expr), (G "h_q3" + 0 : Expr), (G "h_q3$b" : Expr), (G "h_q3$e" : Expr), (2 : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (G "h_q1" + 0 : Expr), (G "h_q1$b" : Expr), (G "h_q1$e" : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (G "h_q2" + 0 : Expr), (G "h_q2$b" : Expr), (G "h_q2$e" : Expr), (G "h_k" + 8 : Expr), (0 : Expr), (0 : Expr), (0 : Expr)] ;;
  WHILE (G "h_p" + 2 <? G "$n") (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_a" ::= G "h_b" ;;
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_c" ::= G "h_b" ;;
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_d" ::= G "h_b" ;;
    G "h_t" ::= G "h_a" % (G "h_m" + 2) ;;
    G "h_w" ::= 1 ;;
    WHEN (G "h_t" <? G "h_m") (
      G "h_v" ::= G "h_t" ;;
      ("$a" ::= G "h_q4" + (24 * G "h_t" + 8) ;;
       ASSERT (G "h_q4$b" <=? G "h_q4" + (24 * G "h_t" + 8) &&? G "h_q4" + (24 * G "h_t" + 8) + 4 <=? G "h_q4$e") ;;
       G "h_i" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      ("$a" ::= G "h_q1" + 2 * G "h_i" ;;
       ASSERT (G "h_q1$b" <=? G "h_q1" + 2 * G "h_i" &&? G "h_q1" + 2 * G "h_i" + 2 <=? G "h_q1$e") ;;
       G "h_u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHILE (G "h_u" !=? 0) (
        ("$a" ::= G "h_q1" + 2 * G "h_i" ;;
         ASSERT (G "h_q1$b" <=? G "h_q1" + 2 * G "h_i" &&? G "h_q1" + 2 * G "h_i" + 2 <=? G "h_q1$e") ;;
         G "h_u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        G "h_v" ::= BV.add 16 (G "h_v") (G "h_u") ;;
        WHEN (G "h_m" <=? G "h_v") (G "h_w" ::= 0) ;;
        G "h_i" ::= G "h_i" + 1 ;;
        "$a" ::= G "h_q1" + 2 * G "h_i" ;;
        ASSERT (G "h_q1$b" <=? G "h_q1" + 2 * G "h_i" &&? G "h_q1" + 2 * G "h_i" + 2 <=? G "h_q1$e") ;;
        G "h_u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0))) ;;
    IF (G "h_w" ==? 1) (
      CALL "cls_at" [G "h_q5" + 0, G "h_q5$b", G "h_q5$e", G "h_d" % 3] ;;
      CALL "super_of" [G "h_q5" + 0, G "h_q5$b", G "h_q5$e", G "h_t", G "h_c" % 4, G "ret_cls_at" + 0, G "ret_cls_at$b", G "ret_cls_at$e"] ;;
      WHEN (G "h_nl" <? 2048) (
        ("$v" ::= BV.cast 64 (G "ret_super_of") ;;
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
        G "h_nl" ::= G "h_nl" + 1)) (
      WHEN (G "h_nl" <? 2048) (
        ("$v" ::= BV.cast 64 (-1) ;;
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
        G "h_nl" ::= G "h_nl" + 1)) ;;
    CALL "sub_of" [G "h_q5" + 0, G "h_q5$b", G "h_q5$e", G "h_a" % G "h_m", G "h_c" % 4] ;;
    WHEN (G "h_nl" <? 2048) (
      ("$v" ::= BV.cast 64 (G "ret_sub_of") ;;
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
    CALL "cls_at" [G "h_q5" + 0, G "h_q5$b", G "h_q5$e", G "h_d" % 3] ;;
    CALL "cls_has" [G "ret_cls_at" + 0, G "ret_cls_at$b", G "ret_cls_at$e", G "h_a"] ;;
    WHEN (G "h_nl" <? 2048) (
      ("$v" ::= BV.cast 64 (G "ret_cls_has") ;;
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
      G "h_nl" ::= G "h_nl" + 1))

def rg_initBody : Cmd :=
  ("$v" ::= V "d" ;;
   "$a" ::= V "ri" + 0 ;;
   ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 8 <=? V "ri$e") ;;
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
  ("$v" ::= V "nr" ;;
   "$a" ::= V "ri" + 8 ;;
   ASSERT (V "ri$b" <=? V "ri" + 8 &&? V "ri" + 8 + 4 <=? V "ri$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "ra" ;;
   "$a" ::= V "ri" + 12 ;;
   ASSERT (V "ri$b" <=? V "ri" + 12 &&? V "ri" + 12 + 4 <=? V "ri$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "pc" ;;
   "$a" ::= V "ri" + 16 ;;
   ASSERT (V "ri$b" <=? V "ri" + 16 &&? V "ri" + 16 + 4 <=? V "ri$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "ri" + 24 ;;
   ASSERT (V "ri$b" <=? V "ri" + 24 &&? V "ri" + 24 + 8 <=? V "ri$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "c$b" ;;
   "mend"⟦V "$a"⟧ ::= V "c$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "dl" ;;
   "$a" ::= V "ri" + 48 ;;
   ASSERT (V "ri$b" <=? V "ri" + 48 &&? V "ri" + 48 + 8 <=? V "ri$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "dl$b" ;;
   "mend"⟦V "$a"⟧ ::= V "dl$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "s" ;;
   "$a" ::= V "ri" + 56 ;;
   ASSERT (V "ri$b" <=? V "ri" + 56 &&? V "ri" + 56 + 8 <=? V "ri$e") ;;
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
  ("$v" ::= V "nc" ;;
   "$a" ::= V "ri" + 32 ;;
   ASSERT (V "ri$b" <=? V "ri" + 32 &&? V "ri" + 32 + 4 <=? V "ri$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "ru" ;;
   "$a" ::= V "ri" + 40 ;;
   ASSERT (V "ri$b" <=? V "ri" + 40 &&? V "ri" + 40 + 8 <=? V "ri$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "ru$b" ;;
   "mend"⟦V "$a"⟧ ::= V "ru$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "nru" ;;
   "$a" ::= V "ri" + 36 ;;
   ASSERT (V "ri$b" <=? V "ri" + 36 &&? V "ri" + 36 + 4 <=? V "ri$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "si" ;;
   "$a" ::= V "ri" + 64 ;;
   ASSERT (V "ri$b" <=? V "ri" + 64 &&? V "ri" + 64 + 8 <=? V "ri$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "si$b" ;;
   "mend"⟦V "$a"⟧ ::= V "si$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "nsi" ;;
   "$a" ::= V "ri" + 72 ;;
   ASSERT (V "ri$b" <=? V "ri" + 72 &&? V "ri" + 72 + 4 <=? V "ri$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= V "enc" ;;
  "$a" ::= V "ri" + 80 ;;
  ASSERT (V "ri$b" <=? V "ri" + 80 &&? V "ri" + 80 + 8 <=? V "ri$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "enc$b" ;;
  "mend"⟦V "$a"⟧ ::= V "enc$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def dl_startBody : Cmd :=
  ("$v" ::= V "v" ;;
   "$a" ::= V "it" + 0 ;;
   ASSERT (V "it$b" <=? V "it" + 0 &&? V "it" + 0 + 2 <=? V "it$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  "$v" ::= V "l" ;;
  "$a" ::= V "it" + 8 ;;
  ASSERT (V "it$b" <=? V "it" + 8 &&? V "it" + 8 + 8 <=? V "it$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "l$b" ;;
  "mend"⟦V "$a"⟧ ::= V "l$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def dl_valBody : Cmd :=
  ("$a" ::= V "it" + 0 ;;
   ASSERT (V "it$b" <=? V "it" + 0 &&? V "it" + 0 + 2 <=? V "it$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  G "ret_dl_val" ::= V "v" ;;
  RET

def dl_stepBody : Cmd :=
  ("$a" ::= V "it" + 8 ;;
   ASSERT (V "it$b" <=? V "it" + 8 &&? V "it" + 8 + 8 <=? V "it$e") ;;
   "l" ::= A "mem" (V "$a") ;;
   "l$b" ::= A "mbase" (V "$a") ;;
   "l$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "l" ==? 0) (
    G "ret_dl_step" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "it" + 8 ;;
   ASSERT (V "it$b" <=? V "it" + 8 &&? V "it" + 8 + 8 <=? V "it$e") ;;
   "l" ::= A "mem" (V "$a") ;;
   "l$b" ::= A "mbase" (V "$a") ;;
   "l$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "l" + 0 ;;
   ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 2 <=? V "l$e") ;;
   "dd" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$a" ::= V "it" + 8 ;;
   ASSERT (V "it$b" <=? V "it" + 8 &&? V "it" + 8 + 8 <=? V "it$e") ;;
   "l" ::= A "mem" (V "$a") ;;
   "l$b" ::= A "mbase" (V "$a") ;;
   "l$e" ::= A "mend" (V "$a")) ;;
  ("l" ::= V "l" + 2 ;;
   "l$b" ::= V "l$b" ;;
   "l$e" ::= V "l$e") ;;
  ("$v" ::= V "l" ;;
   "$a" ::= V "it" + 8 ;;
   ASSERT (V "it$b" <=? V "it" + 8 &&? V "it" + 8 + 8 <=? V "it$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "l$b" ;;
   "mend"⟦V "$a"⟧ ::= V "l$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "it" + 0 ;;
   ASSERT (V "it$b" <=? V "it" + 0 &&? V "it" + 0 + 2 <=? V "it$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= BV.add 16 (V "v") (V "dd") ;;
   "$a" ::= V "it" + 0 ;;
   ASSERT (V "it$b" <=? V "it" + 0 &&? V "it" + 0 + 2 <=? V "it$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  WHEN (V "dd" ==? 0) (
    ("z" ::= 0 ;;
     "z$b" ::= 0 ;;
     "z$e" ::= 0) ;;
    "$v" ::= V "z" ;;
    "$a" ::= V "it" + 8 ;;
    ASSERT (V "it$b" <=? V "it" + 8 &&? V "it" + 8 + 8 <=? V "it$e") ;;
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
  IF (V "dd" !=? 0) (
    G "ret_dl_step" ::= 1 ;;
    RET) (
    G "ret_dl_step" ::= 0 ;;
    RET)

def dl_liveBody : Cmd :=
  ("$a" ::= V "it" + 8 ;;
   ASSERT (V "it$b" <=? V "it" + 8 &&? V "it" + 8 + 8 <=? V "it$e") ;;
   "l" ::= A "mem" (V "$a") ;;
   "l$b" ::= A "mbase" (V "$a") ;;
   "l$e" ::= A "mend" (V "$a")) ;;
  IF (V "l" !=? 0) (
    G "ret_dl_live" ::= 1 ;;
    RET) (
    G "ret_dl_live" ::= 0 ;;
    RET)

def cls_hasBody : Cmd :=
  WHEN (V "c" ==? 0) (
    G "ret_cls_has" ::= 0 ;;
    RET) ;;
  "ib" ::= V "v" % 8 ;;
  "by" ::= V "v" / 8 ;;
  ("$a" ::= V "c" + 16 ;;
   ASSERT (V "c$b" <=? V "c" + 16 &&? V "c" + 16 + 2 <=? V "c$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (V "n" <=? V "by") (
    G "ret_cls_has" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "c" + 8 ;;
   ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
   "set" ::= A "mem" (V "$a") ;;
   "set$b" ::= A "mbase" (V "$a") ;;
   "set$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "set" + V "by" ;;
   ASSERT (V "set$b" <=? V "set" + V "by" &&? V "set" + V "by" + 1 <=? V "set$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (BV.band 32 (V "s") (BV.shl 32 1 (V "ib")) !=? 0) (
    G "ret_cls_has" ::= 1 ;;
    RET) (
    G "ret_cls_has" ::= 0 ;;
    RET)

def cls_atBody : Cmd :=
  ("$a" ::= V "ri" + 32 ;;
   ASSERT (V "ri$b" <=? V "ri" + 32 &&? V "ri" + 32 + 4 <=? V "ri$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "n" <=? V "i") (
    (G "ret_cls_at" ::= 0 ;;
     G "ret_cls_at$b" ::= 0 ;;
     G "ret_cls_at$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "ri" + 24 ;;
   ASSERT (V "ri$b" <=? V "ri" + 24 &&? V "ri" + 24 + 8 <=? V "ri$e") ;;
   "c" ::= A "mem" (V "$a") ;;
   "c$b" ::= A "mbase" (V "$a") ;;
   "c$e" ::= A "mend" (V "$a")) ;;
  ("c" ::= V "c" + 24 * V "i" ;;
   "c$b" ::= V "c$b" ;;
   "c$e" ::= V "c$e") ;;
  (G "ret_cls_at" ::= V "c" + 0 ;;
   G "ret_cls_at$b" ::= V "c$b" ;;
   G "ret_cls_at$e" ::= V "c$e") ;;
  RET

def sub_ofBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [16] ;;
   ("it" ::= G "ret_alloca" + 0 ;;
    "it$b" ::= G "ret_alloca$b" ;;
    "it$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "ri" + 64 ;;
    ASSERT (V "ri$b" <=? V "ri" + 64 &&? V "ri" + 64 + 8 <=? V "ri$e") ;;
    "si" ::= A "mem" (V "$a") ;;
    "si$b" ::= A "mbase" (V "$a") ;;
    "si$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "ri" + 0 ;;
    ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 8 <=? V "ri$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "d" + (24 * V "v" + 12) ;;
    ASSERT (V "d$b" <=? V "d" + (24 * V "v" + 12) &&? V "d" + (24 * V "v" + 12) + 4 <=? V "d$e") ;;
    "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("si" ::= V "si" + 2 * V "o" ;;
    "si$b" ::= V "si$b" ;;
    "si$e" ::= V "si$e") ;;
   ("$a" ::= V "ri" + 48 ;;
    ASSERT (V "ri$b" <=? V "ri" + 48 &&? V "ri" + 48 + 8 <=? V "ri$e") ;;
    "l" ::= A "mem" (V "$a") ;;
    "l$b" ::= A "mbase" (V "$a") ;;
    "l$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "ri" + 0 ;;
    ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 8 <=? V "ri$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "d" + (24 * V "v" + 4) ;;
    ASSERT (V "d$b" <=? V "d" + (24 * V "v" + 4) &&? V "d" + (24 * V "v" + 4) + 4 <=? V "d$e") ;;
    "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("l" ::= V "l" + 2 * V "o" ;;
    "l$b" ::= V "l$b" ;;
    "l$e" ::= V "l$e") ;;
   CALL "dl_start" [V "it" + 0, V "it$b", V "it$e", BV.cast 16 (V "v"), V "l" + 0, V "l$b", V "l$e"] ;;
   CALL "dl_step" [V "it" + 0, V "it$b", V "it$e"] ;;
   CALL "dl_live" [V "it" + 0, V "it$b", V "it$e"] ;;
   WHILE (G "ret_dl_live" !=? 0) (
     ("$a" ::= V "si" + 0 ;;
      ASSERT (V "si$b" <=? V "si" + 0 &&? V "si" + 0 + 2 <=? V "si$e") ;;
      "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     WHEN (V "w" ==? V "k") (
       CALL "dl_val" [V "it" + 0, V "it$b", V "it$e"] ;;
       G "ret_sub_of" ::= G "ret_dl_val" ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     CALL "dl_step" [V "it" + 0, V "it$b", V "it$e"] ;;
     ("si" ::= V "si" + 2 ;;
      "si$b" ::= V "si$b" ;;
      "si$e" ::= V "si$e") ;;
     CALL "dl_live" [V "it" + 0, V "it$b", V "it$e"]) ;;
   G "ret_sub_of" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def super_ofBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [16] ;;
   ("it" ::= G "ret_alloca" + 0 ;;
    "it$b" ::= G "ret_alloca$b" ;;
    "it$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "ri" + 8 ;;
    ASSERT (V "ri$b" <=? V "ri" + 8 &&? V "ri" + 8 + 4 <=? V "ri$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "n" <=? V "v") (
     G "ret_super_of" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "ri" + 48 ;;
    ASSERT (V "ri$b" <=? V "ri" + 48 &&? V "ri" + 48 + 8 <=? V "ri$e") ;;
    "l" ::= A "mem" (V "$a") ;;
    "l$b" ::= A "mbase" (V "$a") ;;
    "l$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "ri" + 0 ;;
    ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 8 <=? V "ri$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "d" + (24 * V "v" + 8) ;;
    ASSERT (V "d$b" <=? V "d" + (24 * V "v" + 8) &&? V "d" + (24 * V "v" + 8) + 4 <=? V "d$e") ;;
    "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("l" ::= V "l" + 2 * V "o" ;;
    "l$b" ::= V "l$b" ;;
    "l$e" ::= V "l$e") ;;
   CALL "dl_start" [V "it" + 0, V "it$b", V "it$e", BV.cast 16 (V "v"), V "l" + 0, V "l$b", V "l$e"] ;;
   CALL "dl_step" [V "it" + 0, V "it$b", V "it$e"] ;;
   CALL "dl_live" [V "it" + 0, V "it$b", V "it$e"] ;;
   WHILE (G "ret_dl_live" !=? 0) (
     CALL "dl_val" [V "it" + 0, V "it$b", V "it$e"] ;;
     "w" ::= G "ret_dl_val" ;;
     CALL "cls_has" [V "c" + 0, V "c$b", V "c$e", V "w"] ;;
     WHEN (G "ret_cls_has" !=? 0) (
       CALL "sub_of" [V "ri" + 0, V "ri$b", V "ri$e", V "w", V "k"] ;;
       WHEN (V "v" ==? G "ret_sub_of") (
         G "ret_super_of" ::= V "w" ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     CALL "dl_step" [V "it" + 0, V "it$b", V "it$e"] ;;
     CALL "dl_live" [V "it" + 0, V "it$b", V "it$e"]) ;;
   G "ret_super_of" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- Sub- and super-registers over difference lists:
a register description of `r = in[0] % 8 + 1` registers over a difference
list of `d = next % 24 + 1` 16-bit values (`next % 7 - 3`) and a closing
zero, a sub-register index table of `d + 8` values (`next % 4`), two
register classes of `next % 3 + 1` set bytes; per register its
sub-register and super-register list offsets (`next % (d + 1)`) and its
sub-register index offset (`next % 8`). Per remaining triple `(a, b, c)`,
with register `a % (r + 2)`, index `b % 4` and class `c % 3` (the third is
past the class count): the matching super-register, when every
super-register the walk meets is below `r` (as a register table
guarantees), else -1; the sub-register of register `a % r`; whether the
class holds register `a`. The harness logs the three. -/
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
    (("rg_init", proc [("ri" : Var), ("ri$b" : Var), ("ri$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("nr" : Var), ("ra" : Var), ("pc" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("nc" : Var), ("ru" : Var), ("ru$b" : Var), ("ru$e" : Var), ("nru" : Var), ("dl" : Var), ("dl$b" : Var), ("dl$e" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("si" : Var), ("si$b" : Var), ("si$e" : Var), ("nsi" : Var), ("enc" : Var), ("enc$b" : Var), ("enc$e" : Var)] ["$a", "$v"] rg_initBody) : PName × Proc),
    (("dl_start", proc ["it", "it$b", "it$e", "v", "l", "l$b", "l$e"] ["$a", "$v"] dl_startBody) : PName × Proc),
    (("dl_val", proc ["it", "it$b", "it$e"] ["v", "$a", "$v"] dl_valBody) : PName × Proc),
    (("dl_step", proc ["it", "it$b", "it$e"] ["dd", "v", "l", "l$b", "l$e", "z", "z$b", "z$e", "$a", "$v"] dl_stepBody) : PName × Proc),
    (("dl_live", proc ["it", "it$b", "it$e"] ["l", "l$b", "l$e", "$a", "$v"] dl_liveBody) : PName × Proc),
    (("cls_has", proc ["c", "c$b", "c$e", "v"] ["ib", "by", "n", "s", "set", "set$b", "set$e", "$a", "$v"] cls_hasBody) : PName × Proc),
    (("cls_at", proc ["ri", "ri$b", "ri$e", "i"] ["n", "c", "c$b", "c$e", "$a", "$v"] cls_atBody) : PName × Proc),
    (("sub_of", proc ["ri", "ri$b", "ri$e", "v", "k"] [("o" : Var), ("w" : Var), ("it" : Var), ("it$b" : Var), ("it$e" : Var), ("si" : Var), ("si$b" : Var), ("si$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("l" : Var), ("l$b" : Var), ("l$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] sub_ofBody) : PName × Proc),
    (("super_of", proc ["ri", "ri$b", "ri$e", "v", "k", "c", "c$b", "c$e"] ["n", "o", "w", "it", "it$b", "it$e", "d", "d$b", "d$e", "l", "l$b", "l$e", "$a", "$v", "$sp"] super_ofBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T3363
