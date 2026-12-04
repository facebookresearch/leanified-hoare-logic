/-
  memsafe benchmark `memsafe_3073`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T3073Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND NCSA
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T3073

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
  G "h_m" ::= G "h_b" % 5 + 1 ;;
  CALL "malloc" [16 * G "h_m"] ;;
  (G "h_q1" ::= G "ret_malloc" + 0 ;;
   G "h_q1$b" ::= G "ret_malloc$b" ;;
   G "h_q1$e" ::= G "ret_malloc$e") ;;
  G "h_i" ::= 0 ;;
  WHILE (G "h_i" <? G "h_m") (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_k" ::= G "h_b" % 5 ;;
    IF (G "h_k" >? 0) (
      CALL "malloc" [8 * G "h_k"] ;;
      G "h_q2" ::= G "ret_malloc" + 0 ;;
      G "h_q2$b" ::= G "ret_malloc$b" ;;
      G "h_q2$e" ::= G "ret_malloc$e") (
      G "h_q2" ::= 0 ;;
      G "h_q2$b" ::= 0 ;;
      G "h_q2$e" ::= 0) ;;
    G "h_c" ::= 0 ;;
    WHILE (G "h_c" <? G "h_k") (
      IF (G "h_p" <? G "$n") (
        ("$a" ::= G "$in" + G "h_p" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
         G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_p" ::= G "h_p" + 1) (
        G "h_b" ::= 0) ;;
      ("$v" ::= G "h_b" ;;
       "$a" ::= G "h_q2" + 8 * G "h_c" ;;
       ASSERT (G "h_q2$b" <=? G "h_q2" + 8 * G "h_c" &&? G "h_q2" + 8 * G "h_c" + 2 <=? G "h_q2$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      IF (G "h_p" <? G "$n") (
        ("$a" ::= G "$in" + G "h_p" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
         G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_p" ::= G "h_p" + 1) (
        G "h_b" ::= 0) ;;
      ("$v" ::= G "h_b" % 8 ;;
       "$a" ::= G "h_q2" + (8 * G "h_c" + 2) ;;
       ASSERT (G "h_q2$b" <=? G "h_q2" + (8 * G "h_c" + 2) &&? G "h_q2" + (8 * G "h_c" + 2) + 1 <=? G "h_q2$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      IF (G "h_p" <? G "$n") (
        ("$a" ::= G "$in" + G "h_p" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
         G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_p" ::= G "h_p" + 1) (
        G "h_b" ::= 0) ;;
      ("$v" ::= G "h_b" % 4 ;;
       "$a" ::= G "h_q2" + (8 * G "h_c" + 3) ;;
       ASSERT (G "h_q2$b" <=? G "h_q2" + (8 * G "h_c" + 3) &&? G "h_q2" + (8 * G "h_c" + 3) + 1 <=? G "h_q2$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      IF (G "h_p" <? G "$n") (
        ("$a" ::= G "$in" + G "h_p" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
         G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_p" ::= G "h_p" + 1) (
        G "h_b" ::= 0) ;;
      IF (G "h_b" % 2 ==? 1) (
        IF (G "h_p" <? G "$n") (
          ("$a" ::= G "$in" + G "h_p" ;;
           ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
           G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
          G "h_p" ::= G "h_p" + 1) (
          G "h_b" ::= 0) ;;
        "$v" ::= 1 + 16 * (G "h_b" % 16) ;;
        "$a" ::= G "h_q2" + (8 * G "h_c" + 4) ;;
        ASSERT (G "h_q2$b" <=? G "h_q2" + (8 * G "h_c" + 4) &&? G "h_q2" + (8 * G "h_c" + 4) + 4 <=? G "h_q2$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) (
        IF (G "h_p" <? G "$n") (
          ("$a" ::= G "$in" + G "h_p" ;;
           ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
           G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
          G "h_p" ::= G "h_p" + 1) (
          G "h_b" ::= 0) ;;
        "$v" ::= 2 * (G "h_b" % 2) ;;
        "$a" ::= G "h_q2" + (8 * G "h_c" + 4) ;;
        ASSERT (G "h_q2$b" <=? G "h_q2" + (8 * G "h_c" + 4) &&? G "h_q2" + (8 * G "h_c" + 4) + 4 <=? G "h_q2$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
      G "h_c" ::= G "h_c" + 1) ;;
    ("$v" ::= G "h_k" ;;
     "$a" ::= G "h_q1" + 16 * G "h_i" ;;
     ASSERT (G "h_q1$b" <=? G "h_q1" + 16 * G "h_i" &&? G "h_q1" + 16 * G "h_i" + 1 <=? G "h_q1$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= G "h_q2" ;;
     "$a" ::= G "h_q1" + (16 * G "h_i" + 8) ;;
     ASSERT (G "h_q1$b" <=? G "h_q1" + (16 * G "h_i" + 8) &&? G "h_q1" + (16 * G "h_i" + 8) + 8 <=? G "h_q1$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "h_q2$b" ;;
     "mend"⟦V "$a"⟧ ::= G "h_q2$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "h_i" ::= G "h_i" + 1) ;;
  CALL "malloc" [960] ;;
  (G "h_r" ::= G "ret_malloc" + 0 ;;
   G "h_r$b" ::= G "ret_malloc$b" ;;
   G "h_r$e" ::= G "ret_malloc$e") ;;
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
  WHILE (G "h_p" <? G "$n") (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_a" ::= G "h_b" ;;
    G "h_c" ::= G "h_a" % G "h_m" ;;
    CALL "rec_reset" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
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
    CALL "memset" [G "h_x" + 0, G "h_x$b", G "h_x$e", 0, 1864] ;;
    CALL "rec_set_code" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_c"] ;;
    CALL "rec_mark_ties" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
    ("$a" ::= G "h_x" + 92 ;;
     ASSERT (G "h_x$b" <=? G "h_x" + 92 &&? G "h_x" + 92 + 1 <=? G "h_x$e") ;;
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
    G "h_i" ::= 0 ;;
    WHILE (G "h_i" <? 4) (
      (("$a" ::= G "h_r" + (822 + G "h_i") ;;
        ASSERT (G "h_r$b" <=? G "h_r" + (822 + G "h_i") &&? G "h_r" + (822 + G "h_i") + 1 <=? G "h_r$e") ;;
        G "h_v" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (G "h_v" >=? 128) (G "h_v" ::= G "h_v" - 256)) ;;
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
    CALL "arg_tied" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_a" % 8] ;;
    WHEN (G "h_nl" <? 2048) (
      ("$v" ::= BV.cast 64 (G "ret_arg_tied") ;;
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
    CALL "arg_ties" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_a" % 8] ;;
    WHEN (G "h_nl" <? 2048) (
      ("$v" ::= BV.cast 64 (G "ret_arg_ties") ;;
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
    CALL "rec_has_cond" [G "h_q1" + 16 * G "h_c", G "h_q1$b", G "h_q1$e"] ;;
    WHEN (G "h_nl" <? 2048) (
      ("$v" ::= BV.cast 64 (G "ret_rec_has_cond") ;;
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
    ("$a" ::= G "h_q1" + 16 * G "h_c" ;;
     ASSERT (G "h_q1$b" <=? G "h_q1" + 16 * G "h_c" &&? G "h_q1" + 16 * G "h_c" + 1 <=? G "h_q1$e") ;;
     G "h_k" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHILE (G "h_i" <? G "h_k") (
      ("$a" ::= G "h_q1" + (16 * G "h_c" + 8) ;;
       ASSERT (G "h_q1$b" <=? G "h_q1" + (16 * G "h_c" + 8) &&? G "h_q1" + (16 * G "h_c" + 8) + 8 <=? G "h_q1$e") ;;
       G "h_q2" ::= A "mem" (V "$a") ;;
       G "h_q2$b" ::= A "mbase" (V "$a") ;;
       G "h_q2$e" ::= A "mend" (V "$a")) ;;
      CALL "od_opt" [G "h_q2" + 8 * G "h_i", G "h_q2$b", G "h_q2$e"] ;;
      WHEN (G "h_nl" <? 2048) (
        ("$v" ::= BV.cast 64 (G "ret_od_opt") ;;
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
      CALL "od_rule" [G "h_q1" + 16 * G "h_c", G "h_q1$b", G "h_q1$e", G "h_i", 0] ;;
      WHEN (G "h_nl" <? 2048) (
        ("$v" ::= BV.cast 64 (G "ret_od_rule") ;;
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
      CALL "od_rule" [G "h_q1" + 16 * G "h_c", G "h_q1$b", G "h_q1$e", G "h_i", 1] ;;
      WHEN (G "h_nl" <? 2048) (
        ("$v" ::= BV.cast 64 (G "ret_od_rule") ;;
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
      G "h_i" ::= G "h_i" + 1 ;;
      "$a" ::= G "h_q1" + 16 * G "h_c" ;;
      ASSERT (G "h_q1$b" <=? G "h_q1" + 16 * G "h_c" &&? G "h_q1" + 16 * G "h_c" + 1 <=? G "h_q1$e") ;;
      G "h_k" ::= A "mem" (V "$a") + 256 * 0))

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

def arg_tiedBody : Cmd :=
  WHEN (V "k" >=? 48) STOP ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 48) (
    ("$a" ::= V "r" + 822 ;;
     "$v" ::= 48 ;;
     ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    (("$a" ::= V "q" + V "i" ;;
      ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "v" >=? 128) ("v" ::= V "v" - 256)) ;;
    WHEN (BV.cast 32 (V "v") ==? V "k") (
      G "ret_arg_tied" ::= 1 ;;
      RET) ;;
    "i" ::= V "i" + 1) ;;
  G "ret_arg_tied" ::= 0 ;;
  RET

def arg_tiesBody : Cmd :=
  WHEN (V "k" >=? 48) STOP ;;
  ("$a" ::= V "r" + 822 ;;
   "$v" ::= 48 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  (("$a" ::= V "q" + V "k" ;;
    ASSERT (V "q$b" <=? V "q" + V "k" &&? V "q" + V "k" + 1 <=? V "q$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "v" >=? 128) ("v" ::= V "v" - 256)) ;;
  IF (V "v" !=? -1) (
    G "ret_arg_ties" ::= 1 ;;
    RET) (
    G "ret_arg_ties" ::= 0 ;;
    RET)

def od_condBody : Cmd :=
  ("$a" ::= V "d" + 2 ;;
   ASSERT (V "d$b" <=? V "d" + 2 &&? V "d" + 2 + 1 <=? V "d$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (BV.band 32 (V "v") 2 !=? 0) (
    G "ret_od_cond" ::= 1 ;;
    RET) (
    G "ret_od_cond" ::= 0 ;;
    RET)

def od_optBody : Cmd :=
  ("$a" ::= V "d" + 2 ;;
   ASSERT (V "d$b" <=? V "d" + 2 &&? V "d" + 2 + 1 <=? V "d$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (BV.band 32 (V "v") 4 !=? 0) (
    G "ret_od_opt" ::= 1 ;;
    RET) (
    G "ret_od_opt" ::= 0 ;;
    RET)

def od_tiedBody : Cmd :=
  ("$a" ::= V "d" + 4 ;;
   ASSERT (V "d$b" <=? V "d" + 4 &&? V "d" + 4 + 4 <=? V "d$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "v") 1 !=? 0) (
    G "ret_od_tied" ::= 1 ;;
    RET) (
    G "ret_od_tied" ::= 0 ;;
    RET)

def od_ruleBody : Cmd :=
  ("$a" ::= V "id" + 8 ;;
   ASSERT (V "id$b" <=? V "id" + 8 &&? V "id" + 8 + 8 <=? V "id$e") ;;
   "oi" ::= A "mem" (V "$a") ;;
   "oi$b" ::= A "mbase" (V "$a") ;;
   "oi$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "oi" + 8 * V "k" ;;
   ASSERT (V "oi$b" <=? V "oi" + 8 * V "k" &&? V "oi" + 8 * V "k" + 8 <=? V "oi$e") ;;
   "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "cs" ::= V "w" / 4294967296 ;;
  ("$a" ::= V "id" + 0 ;;
   ASSERT (V "id$b" <=? V "id" + 0 &&? V "id" + 0 + 1 <=? V "id$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "k" <? V "n" &&? BV.band 32 (V "cs") (BV.shl 32 1 (V "c")) !=? 0) (
    G "ret_od_rule" ::= BV.band 32 (BV.lshr 32 (V "cs") (4 + V "c" * 4)) 15 ;;
    RET) ;;
  G "ret_od_rule" ::= -1 ;;
  RET

def rec_has_condBody : Cmd :=
  ("$a" ::= V "id" + 8 ;;
   ASSERT (V "id$b" <=? V "id" + 8 &&? V "id" + 8 + 8 <=? V "id$e") ;;
   "oi" ::= A "mem" (V "$a") ;;
   "oi$b" ::= A "mbase" (V "$a") ;;
   "oi$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "id" + 0 ;;
   ASSERT (V "id$b" <=? V "id" + 0 &&? V "id" + 0 + 1 <=? V "id$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "n") (
    CALL "od_cond" [V "oi" + 8 * V "i", V "oi$b", V "oi$e"] ;;
    WHEN (G "ret_od_cond" !=? 0) (
      G "ret_rec_has_cond" ::= 1 ;;
      RET) ;;
    "i" ::= V "i" + 1) ;;
  G "ret_rec_has_cond" ::= 0 ;;
  RET

def rec_mark_tiesBody : Cmd :=
  CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
  ("$a" ::= V "ds" + (16 * G "ret_rec_code" + 8) ;;
   ASSERT (V "ds$b" <=? V "ds" + (16 * G "ret_rec_code" + 8) &&? V "ds" + (16 * G "ret_rec_code" + 8) + 8 <=? V "ds$e") ;;
   "oi" ::= A "mem" (V "$a") ;;
   "oi$b" ::= A "mbase" (V "$a") ;;
   "oi$e" ::= A "mend" (V "$a")) ;;
  CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
  ("$a" ::= V "ds" + 16 * G "ret_rec_code" ;;
   ASSERT (V "ds$b" <=? V "ds" + 16 * G "ret_rec_code" &&? V "ds" + 16 * G "ret_rec_code" + 1 <=? V "ds$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "n") (
    CALL "od_tied" [V "oi" + 8 * V "i", V "oi$b", V "oi$e"] ;;
    WHEN (G "ret_od_tied" !=? 0) (
      CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
      CALL "od_rule" [V "ds" + 16 * G "ret_rec_code", V "ds$b", V "ds$e", V "i", 0] ;;
      "k" ::= G "ret_od_rule" ;;
      WHEN (V "k" !=? -1) (
        WHEN (V "i" >=? 48) STOP ;;
        ("$a" ::= V "r" + 822 ;;
         "$v" ::= 48 ;;
         ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$v" ::= V "k" ;;
         "$a" ::= V "q" + V "i" ;;
         ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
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
        WHEN (V "x" !=? 0) (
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
          "$v" ::= 1 ;;
          "$a" ::= V "x" + 92 ;;
          ASSERT (V "x$b" <=? V "x" + 92 &&? V "x" + 92 + 1 <=? V "x$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP))) ;;
    "i" ::= V "i" + 1)

/-- Tie constraints of operand descriptions:
`in[0] % 5 + 1` instruction descriptions, each with `k = next % 5` operand
descriptions (an array of exactly `k`, NULL when `k` is 0): a register
class, flags (`next % 8`), a type (`next % 4`), and constraints: tied to
operand `next % 16` when the next byte is odd, else early clobber when the
next is odd, else none. Per remaining byte `q`, on a reset record of
private code `q % m` with a cleared detail record: the ties recorded
(`rec_mark_ties`); the harness logs the write-back flag, the first four
tie indexes, whether operand `q % 8` is tied or tying, whether the
description has a predicate operand, and per operand its optional-def flag
and its two constraint values. -/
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
    (("arg_tied", proc ["r", "r$b", "r$e", "k"] ["i", "v", "q", "q$b", "q$e", "$a", "$v"] arg_tiedBody) : PName × Proc),
    (("arg_ties", proc ["r", "r$b", "r$e", "k"] ["v", "q", "q$b", "q$e", "$a", "$v"] arg_tiesBody) : PName × Proc),
    (("od_cond", proc ["d", "d$b", "d$e"] ["v", "$a", "$v"] od_condBody) : PName × Proc),
    (("od_opt", proc ["d", "d$b", "d$e"] ["v", "$a", "$v"] od_optBody) : PName × Proc),
    (("od_tied", proc ["d", "d$b", "d$e"] ["v", "$a", "$v"] od_tiedBody) : PName × Proc),
    (("od_rule", proc ["id", "id$b", "id$e", "k", "c"] ["w", "n", "cs", "oi", "oi$b", "oi$e", "$a", "$v"] od_ruleBody) : PName × Proc),
    (("rec_has_cond", proc ["id", "id$b", "id$e"] ["n", "i", "oi", "oi$b", "oi$e", "$a", "$v"] rec_has_condBody) : PName × Proc),
    (("rec_mark_ties", proc ["r", "r$b", "r$e", "ds", "ds$b", "ds$e"] [("n" : Var), ("i" : Var), ("c" : Var), ("k" : Var), ("oi" : Var), ("oi$b" : Var), ("oi$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("$a" : Var), ("$v" : Var)] rec_mark_tiesBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T3073
