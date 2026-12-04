/-
  memsafe benchmark `memsafe_5480`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T5480Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND NCSA
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T5480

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
  IF (G "$n" <? 2) (
    G "h_empty" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_sel" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_det" ::= G "h_sel" / 128 % 2 ;;
    (CALL "calloc" [1, 184] ;;
     (G "h_h" ::= G "ret_calloc" + 0 ;;
      G "h_h$b" ::= G "ret_calloc$b" ;;
      G "h_h$e" ::= G "ret_calloc$e") ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "h_h" + 4 ;;
      ASSERT (G "h_h$b" <=? G "h_h" + 4 &&? G "h_h" + 4 + 4 <=? G "h_h$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     IF (G "h_det" ==? 1) (
       "$v" ::= 3 ;;
       "$a" ::= G "h_h" + 96 ;;
       ASSERT (G "h_h$b" <=? G "h_h" + 96 &&? G "h_h" + 96 + 4 <=? G "h_h$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) (
       "$v" ::= 0 ;;
       "$a" ::= G "h_h" + 96 ;;
       ASSERT (G "h_h$b" <=? G "h_h" + 96 &&? G "h_h" + 96 + 4 <=? G "h_h$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP)) ;;
    CALL "calloc" [1, 960] ;;
    (G "h_r" ::= G "ret_calloc" + 0 ;;
     G "h_r$b" ::= G "ret_calloc$b" ;;
     G "h_r$e" ::= G "ret_calloc$e") ;;
    CALL "rec_reset" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
    (CALL "calloc" [1, 248] ;;
     (G "h_o" ::= G "ret_calloc" + 0 ;;
      G "h_o$b" ::= G "ret_calloc$b" ;;
      G "h_o$e" ::= G "ret_calloc$e") ;;
     WHEN (G "h_det" ==? 1) (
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
    ("$v" ::= G "h_h" ;;
     "$a" ::= G "h_r" + 800 ;;
     ASSERT (G "h_r$b" <=? G "h_r" + 800 &&? G "h_r" + 800 + 8 <=? G "h_r$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "h_h$b" ;;
     "mend"⟦V "$a"⟧ ::= G "h_h$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    WHEN (G "h_det" ==? 1) (CALL "memset" [G "h_x" + 0, G "h_x$b", G "h_x$e", 0, 1864]) ;;
    G "h_off" ::= 2 ;;
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     G "h_k" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_k" ::= G "h_k" % 6 ;;
    G "h_i" ::= 0 ;;
    WHILE (G "h_i" <? G "h_k" &&? G "h_off" <? G "$n") (
      ("$a" ::= G "$in" + G "h_off" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_off" &&? G "$in" + G "h_off" + 1 <=? G "$in$e") ;;
       G "h_v" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (G "h_v" % 2 ==? 0) (
        CALL "emit_r" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_v" % 96]) (
        CALL "emit_k" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_v"]) ;;
      G "h_i" ::= G "h_i" + 1 ;;
      G "h_off" ::= G "h_off" + 1) ;;
    WHILE (G "h_off" <? G "$n") (
      ("$a" ::= G "$in" + G "h_off" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_off" &&? G "$in" + G "h_off" + 1 <=? G "$in$e") ;;
       G "h_v" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_k" ::= G "h_v" / 8 % 3 ;;
      G "h_s" ::= G "h_v" % 7 ;;
      IF (G "h_s" ==? 0) (
        CALL "t_side" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_k", 0, 0, 0, 0] ;;
        WHEN (G "h_nl" <? 2048) (
          ("$v" ::= BV.cast 64 (G "ret_t_side") ;;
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
        IF (G "h_s" ==? 1) (
          CALL "t_cx1" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_k", 0, 0, 0, 0] ;;
          WHEN (G "h_nl" <? 2048) (
            ("$v" ::= BV.cast 64 (G "ret_t_cx1") ;;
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
          IF (G "h_s" ==? 2) (
            CALL "t_cx2" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_k", 0, 0, 0, 0] ;;
            WHEN (G "h_nl" <? 2048) (
              ("$v" ::= BV.cast 64 (G "ret_t_cx2") ;;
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
            IF (G "h_s" ==? 3) (
              CALL "t_cx3" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_k", 0, 0, 0, 0] ;;
              WHEN (G "h_nl" <? 2048) (
                ("$v" ::= BV.cast 64 (G "ret_t_cx3") ;;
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
              IF (G "h_s" ==? 4) (
                CALL "t_cond" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_v" / 8 % 9, 0, 0, 0, 0] ;;
                WHEN (G "h_nl" <? 2048) (
                  ("$v" ::= BV.cast 64 (G "ret_t_cond") ;;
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
                IF (G "h_s" ==? 5) (
                  CALL "t_condz" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_k", 0, 0, 0, 0] ;;
                  WHEN (G "h_nl" <? 2048) (
                    ("$v" ::= BV.cast 64 (G "ret_t_condz") ;;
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
                  CALL "t_par" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_k", 0, 0, 0, 0] ;;
                  WHEN (G "h_nl" <? 2048) (
                    ("$v" ::= BV.cast 64 (G "ret_t_par") ;;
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
                    G "h_nl" ::= G "h_nl" + 1))))))) ;;
      G "h_off" ::= G "h_off" + 1) ;;
    (("$a" ::= G "h_r" + 4 ;;
      ASSERT (G "h_r$b" <=? G "h_r" + 4 &&? G "h_r" + 4 + 1 <=? G "h_r$e") ;;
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
     WHILE (G "h_i" <? G "h_n") (
       ("$a" ::= G "h_r" + (16 + 16 * G "h_i" + 4) ;;
        ASSERT (G "h_r$b" <=? G "h_r" + (16 + 16 * G "h_i" + 4) &&? G "h_r" + (16 + 16 * G "h_i" + 4) + 1 <=? G "h_r$e") ;;
        G "h_k" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (G "h_nl" <? 2048) (
         ("$v" ::= BV.cast 64 (G "h_k") ;;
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
       IF (G "h_k" ==? 1) (
         "$a" ::= G "h_r" + (16 + 16 * G "h_i" + 8) ;;
         ASSERT (G "h_r$b" <=? G "h_r" + (16 + 16 * G "h_i" + 8) &&? G "h_r" + (16 + 16 * G "h_i" + 8) + 4 <=? G "h_r$e") ;;
         G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) (
         ("$a" ::= G "h_r" + (16 + 16 * G "h_i" + 8) ;;
          ASSERT (G "h_r$b" <=? G "h_r" + (16 + 16 * G "h_i" + 8) &&? G "h_r" + (16 + 16 * G "h_i" + 8) + 8 <=? G "h_r$e") ;;
          G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         WHEN (G "h_v" >=? 9223372036854775808) (G "h_v" ::= G "h_v" - 18446744073709551616)) ;;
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
       G "h_i" ::= G "h_i" + 1)) ;;
    WHEN (G "h_det" ==? 1) (
      ("$a" ::= G "h_x" + 356 ;;
       ASSERT (G "h_x$b" <=? G "h_x" + 356 &&? G "h_x" + 356 + 4 <=? G "h_x$e") ;;
       G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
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
      ("$a" ::= G "h_x" + 360 ;;
       ASSERT (G "h_x$b" <=? G "h_x" + 360 &&? G "h_x" + 360 + 4 <=? G "h_x$e") ;;
       G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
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
      ("$a" ::= G "h_x" + 364 ;;
       ASSERT (G "h_x$b" <=? G "h_x" + 364 &&? G "h_x" + 364 + 4 <=? G "h_x$e") ;;
       G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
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
      ("$a" ::= G "h_x" + 368 ;;
       ASSERT (G "h_x$b" <=? G "h_x" + 368 &&? G "h_x" + 368 + 4 <=? G "h_x$e") ;;
       G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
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
      ("$a" ::= G "h_x" + 372 ;;
       ASSERT (G "h_x$b" <=? G "h_x" + 372 &&? G "h_x" + 372 + 4 <=? G "h_x$e") ;;
       G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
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
      ("$a" ::= G "h_x" + 376 ;;
       ASSERT (G "h_x$b" <=? G "h_x" + 376 &&? G "h_x" + 376 + 4 <=? G "h_x$e") ;;
       G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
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
      SKIP))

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

def emit_rBody : Cmd :=
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("o" ::= V "q" + 16 * V "n" ;;
   "o$b" ::= V "q$b" ;;
   "o$e" ::= V "q$e") ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.add 8 (V "n") 1 ;;
   "$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "o" + 0 ;;
   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "o" + 4 ;;
   ASSERT (V "o$b" <=? V "o" + 4 &&? V "o" + 4 + 1 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "o" + 8 ;;
  ASSERT (V "o$b" <=? V "o" + 8 &&? V "o" + 8 + 4 <=? V "o$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def emit_kBody : Cmd :=
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "n" >=? 48) STOP ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("o" ::= V "q" + 16 * V "n" ;;
   "o$b" ::= V "q$b" ;;
   "o$e" ::= V "q$e") ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.add 8 (V "n") 1 ;;
   "$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "o" + 0 ;;
   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "o" + 4 ;;
   ASSERT (V "o$b" <=? V "o" + 4 &&? V "o" + 4 + 1 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "o" + 8 ;;
  ASSERT (V "o$b" <=? V "o" + 8 &&? V "o" + 8 + 8 <=? V "o$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def t_sideBody : Cmd :=
  "s" ::= 3 ;;
  WHEN (V "v" ==? 1) (
    "i" ::= 0 ;;
    ("$a" ::= V "r" + 4 ;;
     ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
     "n" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHILE (V "i" <? V "n") (
      ("$a" ::= V "r" + 16 ;;
       "$v" ::= 768 ;;
       ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
       "e" ::= V "$a" ;;
       "e$b" ::= V "$a" ;;
       "e$e" ::= V "$a" + V "$v") ;;
      ("q" ::= V "e" + 16 * V "i" ;;
       "q$b" ::= V "e$b" ;;
       "q$e" ::= V "e$e") ;;
      (("$a" ::= V "q" + 4 ;;
        ASSERT (V "q$b" <=? V "q" + 4 &&? V "q" + 4 + 1 <=? V "q$e") ;;
        "k" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "k" ==? 1) (
         ("$a" ::= V "q" + 8 ;;
          ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
          "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         IF (V "w" >=? 25 &&? V "w" <=? 56) (
           "$v" ::= BV.cast 32 (V "w" - 25 + 57) ;;
           "$a" ::= V "q" + 8 ;;
           ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) (
           WHEN (V "w" >=? 57 &&? V "w" <=? 88) (
             "$v" ::= BV.cast 32 (V "w" - 57 + 25) ;;
             "$a" ::= V "q" + 8 ;;
             ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP)))) ;;
      "i" ::= V "i" + 1 ;;
      "$a" ::= V "r" + 4 ;;
      ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
      "n" ::= A "mem" (V "$a") + 256 * 0)) ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "o" + 240 ;;
    ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
    "x" ::= A "mem" (V "$a") ;;
    "x$b" ::= A "mbase" (V "$a") ;;
    "x$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "x" ==? 0) (
     G "ret_t_side" ::= 3 ;;
     RET)) ;;
  IF (V "v" ==? 0) (
    "$v" ::= 1 ;;
    "$a" ::= V "x" + 368 ;;
    ASSERT (V "x$b" <=? V "x" + 368 &&? V "x" + 368 + 4 <=? V "x$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    IF (V "v" ==? 1) (
      "$v" ::= 2 ;;
      "$a" ::= V "x" + 368 ;;
      ASSERT (V "x$b" <=? V "x" + 368 &&? V "x" + 368 + 4 <=? V "x$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) (
      ("$v" ::= 0 ;;
       "$a" ::= V "x" + 368 ;;
       ASSERT (V "x$b" <=? V "x" + 368 &&? V "x" + 368 + 4 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "s" ::= 0)) ;;
  G "ret_t_side" ::= V "s" ;;
  RET

def t_cx1Body : Cmd :=
  "s" ::= 3 ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "o" + 240 ;;
    ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
    "x" ::= A "mem" (V "$a") ;;
    "x$b" ::= A "mbase" (V "$a") ;;
    "x$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "x" ==? 0) (
     G "ret_t_cx1" ::= 3 ;;
     RET)) ;;
  IF (V "v" ==? 0) (
    "$v" ::= 0 ;;
    "$a" ::= V "x" + 372 ;;
    ASSERT (V "x$b" <=? V "x" + 372 &&? V "x" + 372 + 4 <=? V "x$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    IF (V "v" ==? 1) (
      ("$v" ::= 1 ;;
       "$a" ::= V "x" + 372 ;;
       ASSERT (V "x$b" <=? V "x" + 372 &&? V "x" + 372 + 4 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$a" ::= V "r" + 16 ;;
       "$v" ::= 768 ;;
       ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
       "e" ::= V "$a" ;;
       "e$b" ::= V "$a" ;;
       "e$e" ::= V "$a" + V "$v") ;;
      ("q" ::= V "e" + 16 * 0 ;;
       "q$b" ::= V "e$b" ;;
       "q$e" ::= V "e$e") ;;
      ("$a" ::= V "q" + 4 ;;
       ASSERT (V "q$b" <=? V "q" + 4 &&? V "q" + 4 + 1 <=? V "q$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "k" ==? 1) (
        ("$a" ::= V "q" + 8 ;;
         ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        IF (V "w" >=? 25 &&? V "w" <=? 56) (
          "$v" ::= BV.cast 32 (V "w" - 25 + 57) ;;
          "$a" ::= V "q" + 8 ;;
          ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) (
          WHEN (V "w" >=? 57 &&? V "w" <=? 88) (
            "$v" ::= BV.cast 32 (V "w" - 57 + 25) ;;
            "$a" ::= V "q" + 8 ;;
            ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP)))) (
      ("$v" ::= 4294967295 ;;
       "$a" ::= V "x" + 372 ;;
       ASSERT (V "x$b" <=? V "x" + 372 &&? V "x" + 372 + 4 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "s" ::= 0)) ;;
  G "ret_t_cx1" ::= V "s" ;;
  RET

def t_cx2Body : Cmd :=
  "s" ::= 3 ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "o" + 240 ;;
    ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
    "x" ::= A "mem" (V "$a") ;;
    "x$b" ::= A "mbase" (V "$a") ;;
    "x$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "x" ==? 0) (
     G "ret_t_cx2" ::= 3 ;;
     RET)) ;;
  IF (V "v" ==? 0) (
    "$v" ::= 0 ;;
    "$a" ::= V "x" + 372 ;;
    ASSERT (V "x$b" <=? V "x" + 372 &&? V "x" + 372 + 4 <=? V "x$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    IF (V "v" ==? 1) (
      ("$v" ::= 1 ;;
       "$a" ::= V "x" + 372 ;;
       ASSERT (V "x$b" <=? V "x" + 372 &&? V "x" + 372 + 4 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$a" ::= V "r" + 16 ;;
       "$v" ::= 768 ;;
       ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
       "e" ::= V "$a" ;;
       "e$b" ::= V "$a" ;;
       "e$e" ::= V "$a" + V "$v") ;;
      ("q" ::= V "e" + 16 * 1 ;;
       "q$b" ::= V "e$b" ;;
       "q$e" ::= V "e$e") ;;
      ("$a" ::= V "q" + 4 ;;
       ASSERT (V "q$b" <=? V "q" + 4 &&? V "q" + 4 + 1 <=? V "q$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "k" ==? 1) (
        ("$a" ::= V "q" + 8 ;;
         ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        IF (V "w" >=? 25 &&? V "w" <=? 56) (
          "$v" ::= BV.cast 32 (V "w" - 25 + 57) ;;
          "$a" ::= V "q" + 8 ;;
          ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) (
          WHEN (V "w" >=? 57 &&? V "w" <=? 88) (
            "$v" ::= BV.cast 32 (V "w" - 57 + 25) ;;
            "$a" ::= V "q" + 8 ;;
            ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP)))) (
      ("$v" ::= 4294967295 ;;
       "$a" ::= V "x" + 372 ;;
       ASSERT (V "x$b" <=? V "x" + 372 &&? V "x" + 372 + 4 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "s" ::= 0)) ;;
  G "ret_t_cx2" ::= V "s" ;;
  RET

def t_cx3Body : Cmd :=
  "s" ::= 3 ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "o" + 240 ;;
    ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
    "x" ::= A "mem" (V "$a") ;;
    "x$b" ::= A "mbase" (V "$a") ;;
    "x$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "x" ==? 0) (
     G "ret_t_cx3" ::= 3 ;;
     RET)) ;;
  IF (V "v" ==? 0) (
    "$v" ::= 0 ;;
    "$a" ::= V "x" + 372 ;;
    ASSERT (V "x$b" <=? V "x" + 372 &&? V "x" + 372 + 4 <=? V "x$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    IF (V "v" ==? 1) (
      ("$v" ::= 2 ;;
       "$a" ::= V "x" + 372 ;;
       ASSERT (V "x$b" <=? V "x" + 372 &&? V "x" + 372 + 4 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$a" ::= V "r" + 16 ;;
       "$v" ::= 768 ;;
       ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
       "e" ::= V "$a" ;;
       "e$b" ::= V "$a" ;;
       "e$e" ::= V "$a" + V "$v") ;;
      ("q" ::= V "e" + 16 * 2 ;;
       "q$b" ::= V "e$b" ;;
       "q$e" ::= V "e$e") ;;
      ("$a" ::= V "q" + 4 ;;
       ASSERT (V "q$b" <=? V "q" + 4 &&? V "q" + 4 + 1 <=? V "q$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "k" ==? 1) (
        ("$a" ::= V "q" + 8 ;;
         ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        IF (V "w" >=? 25 &&? V "w" <=? 56) (
          "$v" ::= BV.cast 32 (V "w" - 25 + 57) ;;
          "$a" ::= V "q" + 8 ;;
          ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) (
          WHEN (V "w" >=? 57 &&? V "w" <=? 88) (
            "$v" ::= BV.cast 32 (V "w" - 57 + 25) ;;
            "$a" ::= V "q" + 8 ;;
            ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 4 <=? V "q$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP)))) (
      ("$v" ::= 4294967295 ;;
       "$a" ::= V "x" + 372 ;;
       ASSERT (V "x$b" <=? V "x" + 372 &&? V "x" + 372 + 4 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "s" ::= 0)) ;;
  G "ret_t_cx3" ::= V "s" ;;
  RET

def t_condBody : Cmd :=
  "s" ::= 3 ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "o" + 240 ;;
    ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
    "x" ::= A "mem" (V "$a") ;;
    "x$b" ::= A "mbase" (V "$a") ;;
    "x$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "x" ==? 0) (
     G "ret_t_cond" ::= 3 ;;
     RET)) ;;
  IF (V "v" ==? 0) (
    "$v" ::= 0 ;;
    "$a" ::= V "x" + 356 ;;
    ASSERT (V "x$b" <=? V "x" + 356 &&? V "x" + 356 + 4 <=? V "x$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    IF (V "v" ==? 7) (
      "$v" ::= 0 ;;
      "$a" ::= V "x" + 356 ;;
      ASSERT (V "x$b" <=? V "x" + 356 &&? V "x" + 356 + 4 <=? V "x$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) (
      IF (V "v" ==? 1) (
        "$v" ::= 57 ;;
        "$a" ::= V "x" + 356 ;;
        ASSERT (V "x$b" <=? V "x" + 356 &&? V "x" + 356 + 4 <=? V "x$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) (
        IF (V "v" ==? 2) (
          "$v" ::= 58 ;;
          "$a" ::= V "x" + 356 ;;
          ASSERT (V "x$b" <=? V "x" + 356 &&? V "x" + 356 + 4 <=? V "x$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) (
          IF (V "v" ==? 3) (
            "$v" ::= 59 ;;
            "$a" ::= V "x" + 356 ;;
            ASSERT (V "x$b" <=? V "x" + 356 &&? V "x" + 356 + 4 <=? V "x$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP) (
            IF (V "v" ==? 4) (
              "$v" ::= 26 ;;
              "$a" ::= V "x" + 356 ;;
              ASSERT (V "x$b" <=? V "x" + 356 &&? V "x" + 356 + 4 <=? V "x$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              SKIP) (
              IF (V "v" ==? 5) (
                "$v" ::= 27 ;;
                "$a" ::= V "x" + 356 ;;
                ASSERT (V "x$b" <=? V "x" + 356 &&? V "x" + 356 + 4 <=? V "x$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                SKIP) (
                IF (V "v" ==? 6) (
                  "$v" ::= 25 ;;
                  "$a" ::= V "x" + 356 ;;
                  ASSERT (V "x$b" <=? V "x" + 356 &&? V "x" + 356 + 4 <=? V "x$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  SKIP) (
                  ("$v" ::= 0 ;;
                   "$a" ::= V "x" + 356 ;;
                   ASSERT (V "x$b" <=? V "x" + 356 &&? V "x" + 356 + 4 <=? V "x$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                   SKIP) ;;
                  "s" ::= 0)))))))) ;;
  G "ret_t_cond" ::= V "s" ;;
  RET

def t_condzBody : Cmd :=
  "s" ::= 3 ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "o" + 240 ;;
    ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
    "x" ::= A "mem" (V "$a") ;;
    "x$b" ::= A "mbase" (V "$a") ;;
    "x$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "x" ==? 0) (
     G "ret_t_condz" ::= 3 ;;
     RET)) ;;
  IF (V "v" ==? 0) (
    "$v" ::= 0 ;;
    "$a" ::= V "x" + 360 ;;
    ASSERT (V "x$b" <=? V "x" + 360 &&? V "x" + 360 + 4 <=? V "x$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    IF (V "v" ==? 1) (
      "$v" ::= 1 ;;
      "$a" ::= V "x" + 360 ;;
      ASSERT (V "x$b" <=? V "x" + 360 &&? V "x" + 360 + 4 <=? V "x$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) (
      ("$v" ::= 0 ;;
       "$a" ::= V "x" + 360 ;;
       ASSERT (V "x$b" <=? V "x" + 360 &&? V "x" + 360 + 4 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "s" ::= 0)) ;;
  G "ret_t_condz" ::= V "s" ;;
  RET

def t_parBody : Cmd :=
  "s" ::= 3 ;;
  (("$a" ::= V "r" + 784 ;;
    ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "o" + 240 ;;
    ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
    "x" ::= A "mem" (V "$a") ;;
    "x$b" ::= A "mbase" (V "$a") ;;
    "x$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "x" ==? 0) (
     G "ret_t_par" ::= 3 ;;
     RET)) ;;
  IF (V "v" ==? 0) (
    "$v" ::= 0 ;;
    "$a" ::= V "x" + 376 ;;
    ASSERT (V "x$b" <=? V "x" + 376 &&? V "x" + 376 + 4 <=? V "x$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    IF (V "v" ==? 1) (
      "$v" ::= 1 ;;
      "$a" ::= V "x" + 376 ;;
      ASSERT (V "x$b" <=? V "x" + 376 &&? V "x" + 376 + 4 <=? V "x$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) (
      ("$v" ::= 4294967295 ;;
       "$a" ::= V "x" + 376 ;;
       ASSERT (V "x$b" <=? V "x" + 376 &&? V "x" + 376 + 4 <=? V "x$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "s" ::= 0)) ;;
  G "ret_t_par" ::= V "s" ;;
  RET

/-- The detail-field decoders of a 32-bit signal processor: side, cross path (on operands 0, 1, 2), condition
register and zero flag, parallel flag, over a record built from the input.

The input's first byte: bit 7 the detail option. The harness resets a
zeroed record linked to a zeroed outer record (its detail record cleared),
appends `in[1] % 6` operands from `in[2..]` (a register `b % 96` for an
even byte `b`, else the immediate `b`), then for each later byte `b`, with
`v = (b >> 3) % 3` (`% 9` for the condition register), logs by `b % 7` the
result of `t_side`, `t_cx1`, `t_cx2`, `t_cx3`, `t_cond`, `t_condz` or
`t_par`; at the end the operands and with the detail option the detail
fields. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_nl" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar), ("h_n" : GVar), ("h_i" : GVar), ("h_k" : GVar), ("h_v" : GVar), ("h_empty" : GVar), ("h_h" : GVar), ("h_h$b" : GVar), ("h_h$e" : GVar), ("h_o" : GVar), ("h_o$b" : GVar), ("h_o$e" : GVar), ("h_x" : GVar), ("h_x$b" : GVar), ("h_x$e" : GVar), ("h_r" : GVar), ("h_r$b" : GVar), ("h_r$e" : GVar), ("h_off" : GVar), ("h_cnt" : GVar), ("h_go" : GVar), ("h_s" : GVar), ("h_sel" : GVar), ("h_det" : GVar), ("h_mode" : GVar), ("h_sz" : GVar), ("h_sz$b" : GVar), ("h_sz$e" : GVar), ("h_ss" : GVar), ("h_ss$b" : GVar), ("h_ss$e" : GVar), ("ret_rec_code" : GVar), ("ret_rec_pub" : GVar), ("ret_rec_nargs" : GVar), ("ret_arg_used" : GVar), ("ret_arg_is_r" : GVar), ("ret_arg_is_k" : GVar), ("ret_arg_r" : GVar), ("ret_arg_k" : GVar), ("ret_rec_arg" : GVar), ("ret_rec_arg$b" : GVar), ("ret_rec_arg$e" : GVar), ("ret_spare_r" : GVar), ("ret_spare_r$b" : GVar), ("ret_spare_r$e" : GVar), ("ret_spare_k" : GVar), ("ret_spare_k$b" : GVar), ("ret_spare_k$e" : GVar), ("ret_name_of" : GVar), ("ret_name_of$b" : GVar), ("ret_name_of$e" : GVar), ("f_room" : GVar), ("f_cnt" : GVar), ("f_dst" : GVar), ("f_dst$b" : GVar), ("f_dst$e" : GVar), ("ret_t_reg" : GVar), ("ret_t_gp" : GVar), ("ret_t_cr" : GVar), ("ret_t_s5" : GVar), ("ret_t_s16" : GVar), ("ret_t_pc7" : GVar), ("ret_t_pc10" : GVar), ("ret_t_pc12" : GVar), ("ret_t_pc21" : GVar), ("ret_t_memsc" : GVar), ("ret_t_mem" : GVar), ("ret_t_mem2" : GVar), ("ret_t_rp5" : GVar), ("ret_t_rp4" : GVar), ("ret_t_cond" : GVar), ("ret_t_condz" : GVar), ("ret_t_par" : GVar), ("ret_t_side" : GVar), ("ret_t_cx1" : GVar), ("ret_t_cx2" : GVar), ("ret_t_cx3" : GVar), ("ret_t_nop" : GVar), ("ret_tdtm" : GVar), ("ret_tdins" : GVar), ("ret_t_decode" : GVar)]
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
    (("emit_r", proc ["r", "r$b", "r$e", "v"] ["n", "q", "q$b", "q$e", "o", "o$b", "o$e", "$a", "$v"] emit_rBody) : PName × Proc),
    (("emit_k", proc ["r", "r$b", "r$e", "v"] ["n", "q", "q$b", "q$e", "o", "o$b", "o$e", "$a", "$v"] emit_kBody) : PName × Proc),
    (("t_side", proc ["r", "r$b", "r$e", "v", "at", "dc", "dc$b", "dc$e"] [("s" : Var), ("i" : Var), ("n" : Var), ("k" : Var), ("w" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("$a" : Var), ("$v" : Var)] t_sideBody) : PName × Proc),
    (("t_cx1", proc ["r", "r$b", "r$e", "v", "at", "dc", "dc$b", "dc$e"] [("s" : Var), ("k" : Var), ("w" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("$a" : Var), ("$v" : Var)] t_cx1Body) : PName × Proc),
    (("t_cx2", proc ["r", "r$b", "r$e", "v", "at", "dc", "dc$b", "dc$e"] [("s" : Var), ("k" : Var), ("w" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("$a" : Var), ("$v" : Var)] t_cx2Body) : PName × Proc),
    (("t_cx3", proc ["r", "r$b", "r$e", "v", "at", "dc", "dc$b", "dc$e"] [("s" : Var), ("k" : Var), ("w" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("$a" : Var), ("$v" : Var)] t_cx3Body) : PName × Proc),
    (("t_cond", proc ["r", "r$b", "r$e", "v", "at", "dc", "dc$b", "dc$e"] ["s", "o", "o$b", "o$e", "x", "x$b", "x$e", "$a", "$v"] t_condBody) : PName × Proc),
    (("t_condz", proc ["r", "r$b", "r$e", "v", "at", "dc", "dc$b", "dc$e"] ["s", "o", "o$b", "o$e", "x", "x$b", "x$e", "$a", "$v"] t_condzBody) : PName × Proc),
    (("t_par", proc ["r", "r$b", "r$e", "v", "at", "dc", "dc$b", "dc$e"] ["s", "o", "o$b", "o$e", "x", "x$b", "x$e", "$a", "$v"] t_parBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T5480
