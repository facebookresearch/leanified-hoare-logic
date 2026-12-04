/-
  memsafe benchmark `memsafe_1155`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T1155Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND NCSA
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T1155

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
  IF (G "$n" <? 1) (
    G "h_empty" ::= 1) (
    (("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      G "h_sel" ::= A "mem" (V "$a") + 256 * 0) ;;
     G "h_det" ::= G "h_sel" / 4 % 2 ;;
     G "h_mode" ::= G "h_sel" % 2 + G "h_sel" / 2 % 2 * 2147483648 ;;
     (CALL "calloc" [1, 184] ;;
      (G "h_h" ::= G "ret_calloc" + 0 ;;
       G "h_h$b" ::= G "ret_calloc$b" ;;
       G "h_h$e" ::= G "ret_calloc$e") ;;
      ("$v" ::= G "h_mode" ;;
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
     CALL "malloc" [960] ;;
     (G "h_r" ::= G "ret_malloc" + 0 ;;
      G "h_r$b" ::= G "ret_malloc$b" ;;
      G "h_r$e" ::= G "ret_malloc$e") ;;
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
     CALL "malloc" [2] ;;
     G "h_sz" ::= G "ret_malloc" + 0 ;;
     G "h_sz$b" ::= G "ret_malloc$b" ;;
     G "h_sz$e" ::= G "ret_malloc$e") ;;
    G "h_off" ::= 1 ;;
    G "h_cnt" ::= 0 ;;
    G "h_go" ::= 1 ;;
    WHILE (G "h_go" ==? 1 &&? G "h_off" <? G "$n" &&? G "h_cnt" <? 8) (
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
      ("$v" ::= G "h_off" - 1 ;;
       "$a" ::= G "h_r" + 792 ;;
       ASSERT (G "h_r$b" <=? G "h_r" + 792 &&? G "h_r" + 792 + 8 <=? G "h_r$e") ;;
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
       "$a" ::= G "h_sz" + 0 ;;
       ASSERT (G "h_sz$b" <=? G "h_sz" + 0 &&? G "h_sz" + 0 + 2 <=? G "h_sz$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      CALL "pf_decode" [(G "h_h" + 0 : Expr), (G "h_h$b" : Expr), (G "h_h$e" : Expr), (G "$in" + G "h_off" : Expr), (G "$in$b" : Expr), (G "$in$e" : Expr), (G "$n" - G "h_off" : Expr), (G "h_r" + 0 : Expr), (G "h_r$b" : Expr), (G "h_r$e" : Expr), (G "h_sz" + 0 : Expr), (G "h_sz$b" : Expr), (G "h_sz$e" : Expr), (G "h_off" - 1 : Expr), (0 : Expr), (0 : Expr), (0 : Expr)] ;;
      WHEN (G "h_nl" <? 2048) (
        ("$v" ::= BV.cast 64 (G "ret_pf_decode") ;;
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
      IF (G "ret_pf_decode" ==? 0) (
        G "h_go" ::= 0) (
        ("$a" ::= G "h_sz" + 0 ;;
         ASSERT (G "h_sz$b" <=? G "h_sz" + 0 &&? G "h_sz" + 0 + 2 <=? G "h_sz$e") ;;
         G "h_s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        WHEN (G "h_nl" <? 2048) (
          ("$v" ::= BV.cast 64 (G "h_s") ;;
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
        ("$a" ::= G "h_r" + 8 ;;
         ASSERT (G "h_r$b" <=? G "h_r" + 8 &&? G "h_r" + 8 + 4 <=? G "h_r$e") ;;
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
        ((("$a" ::= G "h_r" + 4 ;;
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
              WHEN (G "h_v" >=? 9223372036854775808) (
                G "h_v" ::= G "h_v" - 18446744073709551616)) ;;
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
         ("$a" ::= G "h_r" + 8 ;;
          ASSERT (G "h_r$b" <=? G "h_r" + 8 &&? G "h_r" + 8 + 4 <=? G "h_r$e") ;;
          G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         CALL "pf_id" [G "h_h" + 0, G "h_h$b", G "h_h$e", G "h_o" + 0, G "h_o$b", G "h_o$e", G "h_v"] ;;
         ("$a" ::= G "h_o" + 0 ;;
          ASSERT (G "h_o$b" <=? G "h_o" + 0 &&? G "h_o" + 0 + 4 <=? G "h_o$e") ;;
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
         WHEN (G "h_det" ==? 1) (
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
             G "h_i" ::= G "h_i" + 1))) ;;
        G "h_off" ::= G "h_off" + G "h_s" ;;
        G "h_cnt" ::= G "h_cnt" + 1)))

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

def rec_emptyBody : Cmd :=
  "$v" ::= 0 ;;
  "$a" ::= V "r" + 4 ;;
  ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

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

def in16Body : Cmd :=
  ("$a" ::= V "h" + 4 ;;
   ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
   "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "m") 2147483648 !=? 0) (
    ("$a" ::= V "code" + 0 ;;
     ASSERT (V "code$b" <=? V "code" + 0 &&? V "code" + 0 + 1 <=? V "code$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "code" + 1 ;;
     ASSERT (V "code$b" <=? V "code" + 1 &&? V "code" + 1 + 1 <=? V "code$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "ret_in16" ::= BV.bor 32 (BV.shl 32 (V "a") 8) (V "b") ;;
    RET) (
    ("$a" ::= V "code" + 1 ;;
     ASSERT (V "code$b" <=? V "code" + 1 &&? V "code" + 1 + 1 <=? V "code$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "code" + 0 ;;
     ASSERT (V "code$b" <=? V "code" + 0 &&? V "code" + 0 + 1 <=? V "code$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "ret_in16" ::= BV.bor 32 (BV.shl 32 (V "a") 8) (V "b") ;;
    RET)

def in32Body : Cmd :=
  ("$a" ::= V "h" + 4 ;;
   ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
   "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "m") 2147483648 !=? 0) (
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e"] ;;
    "a" ::= G "ret_in16" ;;
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 2, V "code$b", V "code$e"] ;;
    "b" ::= G "ret_in16" ;;
    G "ret_in32" ::= BV.bor 32 (BV.shl 32 (V "a") 16) (V "b") ;;
    RET) (
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 2, V "code$b", V "code$e"] ;;
    "a" ::= G "ret_in16" ;;
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e"] ;;
    "b" ::= G "ret_in16" ;;
    G "ret_in32" ::= BV.bor 32 (BV.shl 32 (V "a") 16) (V "b") ;;
    RET)

def unit_makeBody : Cmd :=
  WHEN (V "n" <? 8) (
    (G "ret_unit_make" ::= 0 ;;
     G "ret_unit_make$b" ::= 0 ;;
     G "ret_unit_make$e" ::= 0) ;;
    RET) ;;
  CALL "malloc" [24] ;;
  ("u" ::= G "ret_malloc" + 0 ;;
   "u$b" ::= G "ret_malloc$b" ;;
   "u$e" ::= G "ret_malloc$e") ;;
  WHEN (V "u" ==? 0) (
    (G "ret_unit_make" ::= 0 ;;
     G "ret_unit_make$b" ::= 0 ;;
     G "ret_unit_make$e" ::= 0) ;;
    RET) ;;
  ("$v" ::= 8 ;;
   "$a" ::= V "u" + 22 ;;
   ASSERT (V "u$b" <=? V "u" + 22 &&? V "u" + 22 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_unit_make" ::= V "u" + 0 ;;
   G "ret_unit_make$b" ::= V "u$b" ;;
   G "ret_unit_make$e" ::= V "u$e") ;;
  RET

def take_classicBody : Cmd :=
  CALL "unit_make" [V "n"] ;;
  ("u" ::= G "ret_unit_make" + 0 ;;
   "u$b" ::= G "ret_unit_make$b" ;;
   "u$e" ::= G "ret_unit_make$e") ;;
  WHEN (V "u" ==? 0) (
    (G "ret_take_classic" ::= 0 ;;
     G "ret_take_classic$b" ::= 0 ;;
     G "ret_take_classic$e" ::= 0) ;;
    RET) ;;
  CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e"] ;;
  ("$v" ::= G "ret_in16" ;;
   "$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "code" + 2 ;;
   ASSERT (V "code$b" <=? V "code" + 2 &&? V "code" + 2 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "u" + 16 ;;
   ASSERT (V "u$b" <=? V "u" + 16 &&? V "u" + 16 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "code" + 3 ;;
   ASSERT (V "code$b" <=? V "code" + 3 &&? V "code" + 3 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "u" + 17 ;;
   ASSERT (V "u$b" <=? V "u" + 17 &&? V "u" + 17 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  CALL "in32" [V "h" + 0, V "h$b", V "h$e", V "code" + 4, V "code$b", V "code$e"] ;;
  ("$v" ::= G "ret_in32" ;;
   "$a" ::= V "u" + 8 ;;
   ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_take_classic" ::= V "u" + 0 ;;
   G "ret_take_classic$b" ::= V "u$b" ;;
   G "ret_take_classic$e" ::= V "u$e") ;;
  RET

def take_wideBody : Cmd :=
  CALL "unit_make" [V "n"] ;;
  ("u" ::= G "ret_unit_make" + 0 ;;
   "u$b" ::= G "ret_unit_make$b" ;;
   "u$e" ::= G "ret_unit_make$e") ;;
  WHEN (V "u" ==? 0) (
    (G "ret_take_wide" ::= 0 ;;
     G "ret_take_wide$b" ::= 0 ;;
     G "ret_take_wide$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "code" + 0 ;;
   ASSERT (V "code$b" <=? V "code" + 0 &&? V "code" + 0 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "code" + 1 ;;
   ASSERT (V "code$b" <=? V "code" + 1 &&? V "code" + 1 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.band 32 (V "c") 15 ;;
   "$a" ::= V "u" + 18 ;;
   ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "code" + 1 ;;
   ASSERT (V "code$b" <=? V "code" + 1 &&? V "code" + 1 + 1 <=? V "code$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.lshr 32 (BV.band 32 (V "c") 240) 4 ;;
   "$a" ::= V "u" + 19 ;;
   ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (V "op" ==? 24) (
    WHEN (V "n" <? 16) (
      CALL "free" [V "u" + 0, V "u$b", V "u$e"] ;;
      (G "ret_take_wide" ::= 0 ;;
       G "ret_take_wide$b" ::= 0 ;;
       G "ret_take_wide$e" ::= 0) ;;
      RET) ;;
    CALL "in32" [V "h" + 0, V "h$b", V "h$e", V "code" + 4, V "code$b", V "code$e"] ;;
    "lo" ::= G "ret_in32" ;;
    CALL "in32" [V "h" + 0, V "h$b", V "h$e", V "code" + 12, V "code$b", V "code$e"] ;;
    ("$v" ::= BV.bor 64 (V "lo") (BV.shl 64 (G "ret_in32") 32) ;;
     "$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "$v" ::= 16 ;;
    "$a" ::= V "u" + 22 ;;
    ASSERT (V "u$b" <=? V "u" + 22 &&? V "u" + 22 + 1 <=? V "u$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) (
    CALL "in16" [V "h" + 0, V "h$b", V "h$e", V "code" + 2, V "code$b", V "code$e"] ;;
    ("$v" ::= G "ret_in16" ;;
     "$a" ::= V "u" + 20 ;;
     ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    CALL "in32" [V "h" + 0, V "h$b", V "h$e", V "code" + 4, V "code$b", V "code$e"] ;;
    "$v" ::= G "ret_in32" ;;
    "$a" ::= V "u" + 8 ;;
    ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  (G "ret_take_wide" ::= V "u" + 0 ;;
   G "ret_take_wide$b" ::= V "u$b" ;;
   G "ret_take_wide$e" ::= V "u$e") ;;
  RET

def dec_loadBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 24 ==? 24) (
      G "ret_dec_load" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 24 ==? 16 ||? BV.band 32 (V "op") 24 ==? 8) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (BV.band 32 (V "op") 7 !=? 0) (
        G "ret_dec_load" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (BV.band 32 (V "op") 224 ==? 32) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_load" ::= 1 ;;
        RET) (
        ("$a" ::= V "u" + 0 ;;
         ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
         "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        WHEN (BV.band 32 (V "op") 224 ==? 64) (
          CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2] ;;
          ("$a" ::= V "u" + 8 ;;
           ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
          G "ret_dec_load" ::= 1 ;;
          RET)) ;;
      G "ret_dec_load" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "md" ::= BV.band 32 (V "op") 224 ;;
    IF (V "md" ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
      G "ret_dec_load" ::= 1 ;;
      RET) (
      IF (V "md" ==? 128) (
        G "ret_dec_load" ::= 1 ;;
        RET) (
        WHEN (V "md" ==? 96) (
          ("$a" ::= V "u" + 8 ;;
           ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
          G "ret_dec_load" ::= 1 ;;
          RET))) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 32 (V "op") 7 ==? 0) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (BV.band 32 (V "op") 224 ==? 32) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_load" ::= 1 ;;
        RET) (
        ("$a" ::= V "u" + 0 ;;
         ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
         "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        WHEN (BV.band 32 (V "op") 224 ==? 64) (
          CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2] ;;
          ("$a" ::= V "u" + 8 ;;
           ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
          G "ret_dec_load" ::= 1 ;;
          RET))) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (BV.band 32 (V "op") 224 ==? 160) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_load" ::= 1 ;;
        RET)) ;;
    G "ret_dec_load" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 7 ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "md" ::= BV.band 32 (V "op") 224 ;;
    IF (V "md" ==? 0) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "op" !=? 24) (
        G "ret_dec_load" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "u" + 18 ;;
       ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <? 13)) (
         G "ret_dec_load" ::= 0 ;;
         RET) ;;
       CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
      G "ret_dec_load" ::= 1 ;;
      RET) (
      IF (V "md" ==? 32) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_load" ::= 1 ;;
        RET) (
        WHEN (V "md" ==? 64) (
          ("$a" ::= V "u" + 19 ;;
           ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
             G "ret_dec_load" ::= 0 ;;
             RET) ;;
           CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
          ("$a" ::= V "u" + 8 ;;
           ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
          G "ret_dec_load" ::= 1 ;;
          RET))) ;;
    G "ret_dec_load" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 224 ==? 96) (
    ("$a" ::= V "u" + 18 ;;
     ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <? 13)) (
       G "ret_dec_load" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 19 ;;
     ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
       G "ret_dec_load" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 20 ;;
     ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
    G "ret_dec_load" ::= 1 ;;
    RET) ;;
  G "ret_dec_load" ::= 0 ;;
  RET

def dec_storeBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "op" !=? BV.bor 32 (BV.bor 32 (BV.band 32 (V "op") 7) 96) 0) (
      G "ret_dec_store" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
    G "ret_dec_store" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 224 ==? 192) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 7 !=? 3) (
      G "ret_dec_store" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 24 !=? 0 &&? BV.band 32 (V "op") 24 !=? 24) (
      G "ret_dec_store" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 18 ;;
     ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
       G "ret_dec_store" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 20 ;;
     ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
    ("$a" ::= V "u" + 19 ;;
     ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
       G "ret_dec_store" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    G "ret_dec_store" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 224 !=? 96) (
    G "ret_dec_store" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 18 ;;
   ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
     G "ret_dec_store" ::= 0 ;;
     RET) ;;
   CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
  ("$a" ::= V "u" + 20 ;;
   ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (BV.band 32 (V "op") 7 ==? 2) (
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
    ("$a" ::= V "u" + 19 ;;
     ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
      G "ret_dec_store" ::= 0 ;;
      RET) ;;
    CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
  G "ret_dec_store" ::= 1 ;;
  RET

def dec_aluBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 >? 160) (
      G "ret_dec_alu" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 128) (
      G "ret_dec_alu" ::= 1 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 32 (V "op") 8 ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
      CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2]) ;;
    G "ret_dec_alu" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 240 >? 208) (
    G "ret_dec_alu" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 240 ==? 208) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 7 ==? 7) (
      G "ret_dec_alu" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "k" !=? 16 &&? V "k" !=? 32 &&? V "k" !=? 64) (
      G "ret_dec_alu" ::= 0 ;;
      RET)) ;;
  ("$a" ::= V "u" + 18 ;;
   ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <? 13)) (
     G "ret_dec_alu" ::= 0 ;;
     RET) ;;
   CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 240 ==? 128) (
    G "ret_dec_alu" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (BV.band 32 (V "op") 240 ==? 208) (
    CALL "rec_code" [V "r" + 0, V "r$b", V "r$e"] ;;
    "c" ::= G "ret_rec_code" ;;
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "rec_set_code" [V "r" + 0, V "r$b", V "r$e", BV.bor 32 (V "c") (BV.shl 32 (BV.cast 32 (V "k")) 4)] ;;
    G "ret_dec_alu" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (BV.band 32 (V "op") 8 ==? 0) (
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
    ("$a" ::= V "u" + 19 ;;
     ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
      G "ret_dec_alu" ::= 0 ;;
      RET) ;;
    CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
  G "ret_dec_alu" ::= 1 ;;
  RET

def dec_jumpBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  IF (V "e" ==? 0) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 >? 64) (
      G "ret_dec_jump" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
      G "ret_dec_jump" ::= 1 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 32 (V "op") 8 ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
      CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2]) ;;
    ("$a" ::= V "u" + 16 ;;
     ASSERT (V "u$b" <=? V "u" + 16 &&? V "u" + 16 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "x"] ;;
    ("$a" ::= V "u" + 17 ;;
     ASSERT (V "u$b" <=? V "u" + 17 &&? V "u" + 17 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "x"]) (
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 >? 208) (
      G "ret_dec_jump" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 144) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (V "op" ==? BV.bor 32 5 144) (
        G "ret_dec_jump" ::= 1 ;;
        RET) (
        G "ret_dec_jump" ::= 0 ;;
        RET)) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 128) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "op" ==? BV.bor 32 5 128) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
        G "ret_dec_jump" ::= 1 ;;
        RET) ;;
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "op" ==? BV.bor 32 (BV.bor 32 5 128) 8) (
        ("$a" ::= V "u" + 8 ;;
         ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "t" ::= BV.add 64 (V "k") 3 ;;
        WHEN (!? (V "t" >=? 3 &&? V "t" <=? 13)) (
          G "ret_dec_jump" ::= 0 ;;
          RET) ;;
        CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "t"] ;;
        G "ret_dec_jump" ::= 1 ;;
        RET) ;;
      G "ret_dec_jump" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (BV.band 32 (V "op") 240 ==? 0) (
      ("$a" ::= V "u" + 0 ;;
       ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
       "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (BV.band 32 (V "op") 8 !=? 0) (
        G "ret_dec_jump" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "u" + 20 ;;
       ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
      G "ret_dec_jump" ::= 1 ;;
      RET) ;;
    ("$a" ::= V "u" + 18 ;;
     ASSERT (V "u$b" <=? V "u" + 18 &&? V "u" + 18 + 1 <=? V "u$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    (WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
       G "ret_dec_jump" ::= 0 ;;
       RET) ;;
     CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 0 ;;
     ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 32 (V "op") 8 ==? 0) (
      ("$a" ::= V "u" + 8 ;;
       ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
       "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) (
      ("$a" ::= V "u" + 19 ;;
       ASSERT (V "u$b" <=? V "u" + 19 &&? V "u" + 19 + 1 <=? V "u$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (!? (V "x" + 3 >=? 3 &&? V "x" + 3 <=? 13)) (
        G "ret_dec_jump" ::= 0 ;;
        RET) ;;
      CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", V "x" + 3]) ;;
    ("$a" ::= V "u" + 20 ;;
     ASSERT (V "u$b" <=? V "u" + 20 &&? V "u" + 20 + 2 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"]) ;;
  G "ret_dec_jump" ::= 1 ;;
  RET

def dec_retBody : Cmd :=
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "v" ::= BV.band 32 (V "op") 24 ;;
  IF (V "v" ==? 0) (
    ("$a" ::= V "u" + 8 ;;
     ASSERT (V "u$b" <=? V "u" + 8 &&? V "u" + 8 + 8 <=? V "u$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "emit_k" [V "r" + 0, V "r$b", V "r$e", V "k"] ;;
    G "ret_dec_ret" ::= 1 ;;
    RET) (
    IF (V "v" ==? 8) (
      CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 2] ;;
      G "ret_dec_ret" ::= 1 ;;
      RET) (
      WHEN (V "v" ==? 16) (
        CALL "emit_r" [V "r" + 0, V "r$b", V "r$e", 1] ;;
        G "ret_dec_ret" ::= 1 ;;
        RET))) ;;
  G "ret_dec_ret" ::= 0 ;;
  RET

def dec_miscBody : Cmd :=
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "v" ::= BV.xor 32 (V "op") 7 ;;
  IF (V "v" ==? 0 ||? V "v" ==? 128) (
    G "ret_dec_misc" ::= 1 ;;
    RET) (
    G "ret_dec_misc" ::= 0 ;;
    RET)

def dec_oneBody : Cmd :=
  ("$a" ::= V "r" + 784 ;;
   ASSERT (V "r$b" <=? V "r" + 784 &&? V "r" + 784 + 8 <=? V "r$e") ;;
   "o" ::= A "mem" (V "$a") ;;
   "o$b" ::= A "mbase" (V "$a") ;;
   "o$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "x" !=? 0) (CALL "memset" [V "x" + 0, V "x$b", V "x$e", 0, 96 + 104]) ;;
  CALL "rec_empty" [V "r" + 0, V "r$b", V "r$e"] ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  CALL "rec_set_code" [V "r" + 0, V "r$b", V "r$e", V "op"] ;;
  ("$a" ::= V "u" + 0 ;;
   ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 2 <=? V "u$e") ;;
   "op" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "c" ::= BV.band 32 (V "op") 7 ;;
  IF (V "c" ==? 0) (
    CALL "dec_load" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
    G "ret_dec_one" ::= G "ret_dec_load" ;;
    RET) (
    IF (V "c" ==? 1) (
      CALL "dec_load" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
      G "ret_dec_one" ::= G "ret_dec_load" ;;
      RET) (
      IF (V "c" ==? 2) (
        CALL "dec_store" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
        G "ret_dec_one" ::= G "ret_dec_store" ;;
        RET) (
        IF (V "c" ==? 3) (
          CALL "dec_store" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
          G "ret_dec_one" ::= G "ret_dec_store" ;;
          RET) (
          IF (V "c" ==? 4) (
            CALL "dec_alu" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
            G "ret_dec_one" ::= G "ret_dec_alu" ;;
            RET) (
            IF (V "c" ==? 5) (
              CALL "dec_jump" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
              G "ret_dec_one" ::= G "ret_dec_jump" ;;
              RET) (
              IF (V "c" ==? 6) (
                (("$a" ::= V "h" + 4 ;;
                  ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
                  "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                 "e" ::= BV.band 32 (V "e") 1) ;;
                WHEN (V "e" !=? 0) (
                  G "ret_dec_one" ::= 0 ;;
                  RET) ;;
                CALL "dec_ret" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
                G "ret_dec_one" ::= G "ret_dec_ret" ;;
                RET) (
                IF (V "c" ==? 7) (
                  (("$a" ::= V "h" + 4 ;;
                    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
                    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   "e" ::= BV.band 32 (V "e") 1) ;;
                  IF (V "e" !=? 0) (
                    CALL "dec_alu" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
                    G "ret_dec_one" ::= G "ret_dec_alu" ;;
                    RET) (
                    CALL "dec_misc" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
                    G "ret_dec_one" ::= G "ret_dec_misc" ;;
                    RET)) (
                  G "ret_dec_one" ::= 0 ;;
                  RET))))))))

def pf_decodeBody : Cmd :=
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  IF (V "e" !=? 0) (
    CALL "take_wide" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e", V "n"] ;;
    "u" ::= G "ret_take_wide" + 0 ;;
    "u$b" ::= G "ret_take_wide$b" ;;
    "u$e" ::= G "ret_take_wide$e") (
    CALL "take_classic" [V "h" + 0, V "h$b", V "h$e", V "code" + 0, V "code$b", V "code$e", V "n"] ;;
    "u" ::= G "ret_take_classic" + 0 ;;
    "u$b" ::= G "ret_take_classic$b" ;;
    "u$e" ::= G "ret_take_classic$e") ;;
  WHEN (V "u" ==? 0) (
    G "ret_pf_decode" ::= 0 ;;
    RET) ;;
  CALL "dec_one" [V "h" + 0, V "h$b", V "h$e", V "r" + 0, V "r$b", V "r$e", V "u" + 0, V "u$b", V "u$e"] ;;
  WHEN (G "ret_dec_one" ==? 0) (
    CALL "free" [V "u" + 0, V "u$b", V "u$e"] ;;
    G "ret_pf_decode" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "u" + 22 ;;
   ASSERT (V "u$b" <=? V "u" + 22 &&? V "u" + 22 + 1 <=? V "u$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "s" ;;
   "$a" ::= V "size" + 0 ;;
   ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 2 <=? V "size$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  CALL "free" [V "u" + 0, V "u$b", V "u$e"] ;;
  G "ret_pf_decode" ::= 1 ;;
  RET

def id_loadBody : Cmd :=
  "s" ::= BV.band 32 (V "op") 24 ;;
  IF (V "s" ==? 0) (
    IF (BV.band 32 (V "op") 7 ==? 0) (
      G "ret_id_load" ::= 33 ;;
      RET) (
      G "ret_id_load" ::= 37 ;;
      RET)) (
    IF (V "s" ==? 8) (
      IF (BV.band 32 (V "op") 7 ==? 0) (
        G "ret_id_load" ::= 34 ;;
        RET) (
        G "ret_id_load" ::= 38 ;;
        RET)) (
      IF (V "s" ==? 16) (
        IF (BV.band 32 (V "op") 7 ==? 0) (
          G "ret_id_load" ::= 35 ;;
          RET) (
          G "ret_id_load" ::= 39 ;;
          RET)) (
        WHEN (V "s" ==? 24) (
          IF (BV.band 32 (V "op") 7 ==? 0) (
            G "ret_id_load" ::= 36 ;;
            RET) (
            G "ret_id_load" ::= 40 ;;
            RET))))) ;;
  G "ret_id_load" ::= 0 ;;
  RET

def id_storeBody : Cmd :=
  WHEN (V "op" ==? 195) (
    G "ret_id_store" ::= 49 ;;
    RET) ;;
  WHEN (V "op" ==? 219) (
    G "ret_id_store" ::= 50 ;;
    RET) ;;
  "s" ::= BV.band 32 (V "op") 24 ;;
  IF (V "s" ==? 0) (
    IF (BV.band 32 (V "op") 7 ==? 2) (
      G "ret_id_store" ::= 41 ;;
      RET) (
      G "ret_id_store" ::= 45 ;;
      RET)) (
    IF (V "s" ==? 8) (
      IF (BV.band 32 (V "op") 7 ==? 2) (
        G "ret_id_store" ::= 42 ;;
        RET) (
        G "ret_id_store" ::= 46 ;;
        RET)) (
      IF (V "s" ==? 16) (
        IF (BV.band 32 (V "op") 7 ==? 2) (
          G "ret_id_store" ::= 43 ;;
          RET) (
          G "ret_id_store" ::= 47 ;;
          RET)) (
        WHEN (V "s" ==? 24) (
          IF (BV.band 32 (V "op") 7 ==? 2) (
            G "ret_id_store" ::= 44 ;;
            RET) (
            G "ret_id_store" ::= 48 ;;
            RET))))) ;;
  G "ret_id_store" ::= 0 ;;
  RET

def id_aluBody : Cmd :=
  WHEN (BV.band 32 (V "op") 240 ==? 208) (
    "t" ::= BV.xor 32 (BV.xor 32 (V "op") 4) 208 ;;
    IF (V "t" ==? 256) (
      G "ret_id_alu" ::= 27 ;;
      RET) (
      IF (V "t" ==? 512) (
        G "ret_id_alu" ::= 28 ;;
        RET) (
        IF (V "t" ==? 1024) (
          G "ret_id_alu" ::= 29 ;;
          RET) (
          IF (V "t" ==? 264) (
            G "ret_id_alu" ::= 30 ;;
            RET) (
            IF (V "t" ==? 520) (
              G "ret_id_alu" ::= 31 ;;
              RET) (
              WHEN (V "t" ==? 1032) (
                G "ret_id_alu" ::= 32 ;;
                RET)))))) ;;
    G "ret_id_alu" ::= 0 ;;
    RET) ;;
  "s" ::= BV.band 32 (V "op") 240 ;;
  IF (V "s" ==? 0) (
    IF (BV.band 32 (V "op") 7 ==? 4) (
      G "ret_id_alu" ::= 1 ;;
      RET) (
      G "ret_id_alu" ::= 14 ;;
      RET)) (
    IF (V "s" ==? 16) (
      IF (BV.band 32 (V "op") 7 ==? 4) (
        G "ret_id_alu" ::= 2 ;;
        RET) (
        G "ret_id_alu" ::= 15 ;;
        RET)) (
      IF (V "s" ==? 32) (
        IF (BV.band 32 (V "op") 7 ==? 4) (
          G "ret_id_alu" ::= 3 ;;
          RET) (
          G "ret_id_alu" ::= 16 ;;
          RET)) (
        IF (V "s" ==? 48) (
          IF (BV.band 32 (V "op") 7 ==? 4) (
            G "ret_id_alu" ::= 4 ;;
            RET) (
            G "ret_id_alu" ::= 17 ;;
            RET)) (
          IF (V "s" ==? 64) (
            IF (BV.band 32 (V "op") 7 ==? 4) (
              G "ret_id_alu" ::= 5 ;;
              RET) (
              G "ret_id_alu" ::= 18 ;;
              RET)) (
            IF (V "s" ==? 80) (
              IF (BV.band 32 (V "op") 7 ==? 4) (
                G "ret_id_alu" ::= 6 ;;
                RET) (
                G "ret_id_alu" ::= 19 ;;
                RET)) (
              IF (V "s" ==? 96) (
                IF (BV.band 32 (V "op") 7 ==? 4) (
                  G "ret_id_alu" ::= 7 ;;
                  RET) (
                  G "ret_id_alu" ::= 20 ;;
                  RET)) (
                IF (V "s" ==? 112) (
                  IF (BV.band 32 (V "op") 7 ==? 4) (
                    G "ret_id_alu" ::= 8 ;;
                    RET) (
                    G "ret_id_alu" ::= 21 ;;
                    RET)) (
                  IF (V "s" ==? 128) (
                    IF (BV.band 32 (V "op") 7 ==? 4) (
                      G "ret_id_alu" ::= 9 ;;
                      RET) (
                      G "ret_id_alu" ::= 22 ;;
                      RET)) (
                    IF (V "s" ==? 144) (
                      IF (BV.band 32 (V "op") 7 ==? 4) (
                        G "ret_id_alu" ::= 10 ;;
                        RET) (
                        G "ret_id_alu" ::= 23 ;;
                        RET)) (
                      IF (V "s" ==? 160) (
                        IF (BV.band 32 (V "op") 7 ==? 4) (
                          G "ret_id_alu" ::= 11 ;;
                          RET) (
                          G "ret_id_alu" ::= 24 ;;
                          RET)) (
                        IF (V "s" ==? 176) (
                          IF (BV.band 32 (V "op") 7 ==? 4) (
                            G "ret_id_alu" ::= 12 ;;
                            RET) (
                            G "ret_id_alu" ::= 25 ;;
                            RET)) (
                          WHEN (V "s" ==? 192) (
                            IF (BV.band 32 (V "op") 7 ==? 4) (
                              G "ret_id_alu" ::= 13 ;;
                              RET) (
                              G "ret_id_alu" ::= 26 ;;
                              RET)))))))))))))) ;;
  G "ret_id_alu" ::= 0 ;;
  RET

def id_jumpBody : Cmd :=
  WHEN (V "op" ==? 141) (
    G "ret_id_jump" ::= 60 ;;
    RET) ;;
  "s" ::= BV.band 32 (V "op") 240 ;;
  IF (V "s" ==? 0) (
    G "ret_id_jump" ::= 51 ;;
    RET) (
    IF (V "s" ==? 16) (
      G "ret_id_jump" ::= 52 ;;
      RET) (
      IF (V "s" ==? 32) (
        G "ret_id_jump" ::= 53 ;;
        RET) (
        IF (V "s" ==? 48) (
          G "ret_id_jump" ::= 54 ;;
          RET) (
          IF (V "s" ==? 64) (
            G "ret_id_jump" ::= 55 ;;
            RET) (
            IF (V "s" ==? 80) (
              G "ret_id_jump" ::= 56 ;;
              RET) (
              IF (V "s" ==? 96) (
                G "ret_id_jump" ::= 57 ;;
                RET) (
                IF (V "s" ==? 112) (
                  G "ret_id_jump" ::= 58 ;;
                  RET) (
                  IF (V "s" ==? 128) (
                    G "ret_id_jump" ::= 59 ;;
                    RET) (
                    IF (V "s" ==? 144) (
                      G "ret_id_jump" ::= 61 ;;
                      RET) (
                      IF (V "s" ==? 160) (
                        G "ret_id_jump" ::= 62 ;;
                        RET) (
                        IF (V "s" ==? 176) (
                          G "ret_id_jump" ::= 63 ;;
                          RET) (
                          IF (V "s" ==? 192) (
                            G "ret_id_jump" ::= 64 ;;
                            RET) (
                            WHEN (V "s" ==? 208) (
                              G "ret_id_jump" ::= 65 ;;
                              RET)))))))))))))) ;;
  G "ret_id_jump" ::= 0 ;;
  RET

def rg_noteBody : Cmd :=
  WHEN (V "id" ==? 0) RET ;;
  (("$a" ::= V "h" + 4 ;;
    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "e" ::= BV.band 32 (V "e") 1) ;;
  WHEN (V "e" !=? 0) (
    IF (V "id" ==? 33 ||? (V "id" ==? 34 ||? (V "id" ==? 35 ||? (V "id" ==? 36 ||? BExpr.ff)))) (
      WHEN (BV.band 32 (V "op") 224 ==? 32 ||? BV.band 32 (V "op") 224 ==? 64) (
        ("$a" ::= V "x" + 82 ;;
         ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "x" + 42 ;;
         "$v" ::= 40 ;;
         ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$v" ::= 3 ;;
         "$a" ::= V "q" + 2 * V "c" ;;
         ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("$a" ::= V "x" + 82 ;;
         ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.add 8 (V "c") 1 ;;
        "$a" ::= V "x" + 82 ;;
        ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) (
      WHEN (V "id" ==? 61) (
        ("$a" ::= V "x" + 40 ;;
         ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "x" + 0 ;;
         "$v" ::= 40 ;;
         ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$v" ::= 3 ;;
         "$a" ::= V "q" + 2 * V "c" ;;
         ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("$a" ::= V "x" + 40 ;;
         ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.add 8 (V "c") 1 ;;
        "$a" ::= V "x" + 40 ;;
        ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) ;;
    RET) ;;
  "m" ::= BV.band 32 (V "op") 7 ;;
  IF (V "m" ==? 0) (
    ("$a" ::= V "x" + 82 ;;
     ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "x" + 42 ;;
     "$v" ::= 40 ;;
     ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$v" ::= 1 ;;
     "$a" ::= V "q" + 2 * V "c" ;;
     ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$a" ::= V "x" + 82 ;;
     ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "$v" ::= BV.add 8 (V "c") 1 ;;
    "$a" ::= V "x" + 82 ;;
    ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) (
    IF (V "m" ==? 1) (
      ("$a" ::= V "x" + 82 ;;
       ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= V "x" + 42 ;;
       "$v" ::= 40 ;;
       ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$v" ::= 2 ;;
       "$a" ::= V "q" + 2 * V "c" ;;
       ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("$a" ::= V "x" + 82 ;;
       ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      "$v" ::= BV.add 8 (V "c") 1 ;;
      "$a" ::= V "x" + 82 ;;
      ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      IF (V "m" ==? 2) (
        ("$a" ::= V "x" + 40 ;;
         ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "x" + 0 ;;
         "$v" ::= 40 ;;
         ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$v" ::= 1 ;;
         "$a" ::= V "q" + 2 * V "c" ;;
         ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("$a" ::= V "x" + 40 ;;
         ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.add 8 (V "c") 1 ;;
        "$a" ::= V "x" + 40 ;;
        ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        IF (V "m" ==? 3) (
          ("$a" ::= V "x" + 40 ;;
           ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "x" + 0 ;;
           "$v" ::= 40 ;;
           ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
           "q" ::= V "$a" ;;
           "q$b" ::= V "$a" ;;
           "q$e" ::= V "$a" + V "$v") ;;
          ("$v" ::= 2 ;;
           "$a" ::= V "q" + 2 * V "c" ;;
           ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           SKIP) ;;
          ("$a" ::= V "x" + 40 ;;
           ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          "$v" ::= BV.add 8 (V "c") 1 ;;
          "$a" ::= V "x" + 40 ;;
          ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) (
          IF (V "m" ==? 4) (
            (("$a" ::= V "x" + 40 ;;
              ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("$a" ::= V "x" + 0 ;;
              "$v" ::= 40 ;;
              ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             ("$v" ::= 1 ;;
              "$a" ::= V "q" + 2 * V "c" ;;
              ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              SKIP) ;;
             ("$a" ::= V "x" + 40 ;;
              ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             "$v" ::= BV.add 8 (V "c") 1 ;;
             "$a" ::= V "x" + 40 ;;
             ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$a" ::= V "x" + 82 ;;
             ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$a" ::= V "x" + 42 ;;
             "$v" ::= 40 ;;
             ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
             "q" ::= V "$a" ;;
             "q$b" ::= V "$a" ;;
             "q$e" ::= V "$a" + V "$v") ;;
            ("$v" ::= 1 ;;
             "$a" ::= V "q" + 2 * V "c" ;;
             ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             SKIP) ;;
            ("$a" ::= V "x" + 82 ;;
             ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            "$v" ::= BV.add 8 (V "c") 1 ;;
            "$a" ::= V "x" + 82 ;;
            ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) (
            IF (V "m" ==? 5) (
              WHEN (V "id" !=? 51) (
                ("$a" ::= V "x" + 40 ;;
                 ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                ("$a" ::= V "x" + 0 ;;
                 "$v" ::= 40 ;;
                 ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                 "q" ::= V "$a" ;;
                 "q$b" ::= V "$a" ;;
                 "q$e" ::= V "$a" + V "$v") ;;
                ("$v" ::= 1 ;;
                 "$a" ::= V "q" + 2 * V "c" ;;
                 ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 SKIP) ;;
                ("$a" ::= V "x" + 40 ;;
                 ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                "$v" ::= BV.add 8 (V "c") 1 ;;
                "$a" ::= V "x" + 40 ;;
                ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP)) (
              WHEN (V "m" ==? 7) (
                IF (V "id" ==? 67) (
                  (("$a" ::= V "x" + 40 ;;
                    ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   ("$a" ::= V "x" + 0 ;;
                    "$v" ::= 40 ;;
                    ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                    "q" ::= V "$a" ;;
                    "q$b" ::= V "$a" ;;
                    "q$e" ::= V "$a" + V "$v") ;;
                   ("$v" ::= 1 ;;
                    "$a" ::= V "q" + 2 * V "c" ;;
                    ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    SKIP) ;;
                   ("$a" ::= V "x" + 40 ;;
                    ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   "$v" ::= BV.add 8 (V "c") 1 ;;
                   "$a" ::= V "x" + 40 ;;
                   ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 82 ;;
                   ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  ("$a" ::= V "x" + 42 ;;
                   "$v" ::= 40 ;;
                   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                   "q" ::= V "$a" ;;
                   "q$b" ::= V "$a" ;;
                   "q$e" ::= V "$a" + V "$v") ;;
                  ("$v" ::= 2 ;;
                   "$a" ::= V "q" + 2 * V "c" ;;
                   ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 82 ;;
                   ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  "$v" ::= BV.add 8 (V "c") 1 ;;
                  "$a" ::= V "x" + 82 ;;
                  ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  SKIP) (
                  (("$a" ::= V "x" + 40 ;;
                    ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   ("$a" ::= V "x" + 0 ;;
                    "$v" ::= 40 ;;
                    ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                    "q" ::= V "$a" ;;
                    "q$b" ::= V "$a" ;;
                    "q$e" ::= V "$a" + V "$v") ;;
                   ("$v" ::= 2 ;;
                    "$a" ::= V "q" + 2 * V "c" ;;
                    ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    SKIP) ;;
                   ("$a" ::= V "x" + 40 ;;
                    ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   "$v" ::= BV.add 8 (V "c") 1 ;;
                   "$a" ::= V "x" + 40 ;;
                   ASSERT (V "x$b" <=? V "x" + 40 &&? V "x" + 40 + 1 <=? V "x$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 82 ;;
                   ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  ("$a" ::= V "x" + 42 ;;
                   "$v" ::= 40 ;;
                   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                   "q" ::= V "$a" ;;
                   "q$b" ::= V "$a" ;;
                   "q$e" ::= V "$a" + V "$v") ;;
                  ("$v" ::= 1 ;;
                   "$a" ::= V "q" + 2 * V "c" ;;
                   ASSERT (V "q$b" <=? V "q" + 2 * V "c" &&? V "q" + 2 * V "c" + 2 <=? V "q$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 82 ;;
                   ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  "$v" ::= BV.add 8 (V "c") 1 ;;
                  "$a" ::= V "x" + 82 ;;
                  ASSERT (V "x$b" <=? V "x" + 82 &&? V "x" + 82 + 1 <=? V "x$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  SKIP))))))))

def pf_idBody : Cmd :=
  ("$a" ::= V "o" + 240 ;;
   ASSERT (V "o$b" <=? V "o" + 240 &&? V "o" + 240 + 8 <=? V "o$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  "id" ::= 0 ;;
  "m" ::= BV.band 32 (V "op") 7 ;;
  IF (V "m" ==? 0) (
    CALL "id_load" [V "op"] ;;
    "id" ::= G "ret_id_load" ;;
    WHEN (V "x" !=? 0) (
      ("$a" ::= V "x" + 91 ;;
       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= V "x" + 83 ;;
       "$v" ::= 8 ;;
       ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$v" ::= 1 ;;
       "$a" ::= V "q" + V "c" ;;
       ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= V "x" + 91 ;;
       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      "$v" ::= BV.add 8 (V "c") 1 ;;
      "$a" ::= V "x" + 91 ;;
      ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP)) (
    IF (V "m" ==? 1) (
      CALL "id_load" [V "op"] ;;
      "id" ::= G "ret_id_load" ;;
      WHEN (V "x" !=? 0) (
        ("$a" ::= V "x" + 91 ;;
         ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "x" + 83 ;;
         "$v" ::= 8 ;;
         ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$v" ::= 1 ;;
         "$a" ::= V "q" + V "c" ;;
         ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$a" ::= V "x" + 91 ;;
         ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.add 8 (V "c") 1 ;;
        "$a" ::= V "x" + 91 ;;
        ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) (
      IF (V "m" ==? 2) (
        CALL "id_store" [V "op"] ;;
        "id" ::= G "ret_id_store" ;;
        WHEN (V "x" !=? 0) (
          ("$a" ::= V "x" + 91 ;;
           ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "x" + 83 ;;
           "$v" ::= 8 ;;
           ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
           "q" ::= V "$a" ;;
           "q$b" ::= V "$a" ;;
           "q$e" ::= V "$a" + V "$v") ;;
          ("$v" ::= 2 ;;
           "$a" ::= V "q" + V "c" ;;
           ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$a" ::= V "x" + 91 ;;
           ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          "$v" ::= BV.add 8 (V "c") 1 ;;
          "$a" ::= V "x" + 91 ;;
          ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP)) (
        IF (V "m" ==? 3) (
          CALL "id_store" [V "op"] ;;
          "id" ::= G "ret_id_store" ;;
          WHEN (V "x" !=? 0) (
            ("$a" ::= V "x" + 91 ;;
             ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$a" ::= V "x" + 83 ;;
             "$v" ::= 8 ;;
             ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
             "q" ::= V "$a" ;;
             "q$b" ::= V "$a" ;;
             "q$e" ::= V "$a" + V "$v") ;;
            ("$v" ::= 2 ;;
             "$a" ::= V "q" + V "c" ;;
             ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$a" ::= V "x" + 91 ;;
             ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            "$v" ::= BV.add 8 (V "c") 1 ;;
            "$a" ::= V "x" + 91 ;;
            ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP)) (
          IF (V "m" ==? 4) (
            CALL "id_alu" [V "op"] ;;
            "id" ::= G "ret_id_alu" ;;
            WHEN (V "x" !=? 0) (
              ("$a" ::= V "x" + 91 ;;
               ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              ("$a" ::= V "x" + 83 ;;
               "$v" ::= 8 ;;
               ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
               "q" ::= V "$a" ;;
               "q$b" ::= V "$a" ;;
               "q$e" ::= V "$a" + V "$v") ;;
              ("$v" ::= 3 ;;
               "$a" ::= V "q" + V "c" ;;
               ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              ("$a" ::= V "x" + 91 ;;
               ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              "$v" ::= BV.add 8 (V "c") 1 ;;
              "$a" ::= V "x" + 91 ;;
              ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP)) (
            IF (V "m" ==? 5) (
              "g" ::= 4 ;;
              CALL "id_jump" [V "op"] ;;
              "id" ::= G "ret_id_jump" ;;
              IF (V "id" ==? 59 ||? V "id" ==? 60) (
                "g" ::= 5) (
                WHEN (V "id" ==? 61) ("g" ::= 6)) ;;
              WHEN (V "x" !=? 0) (
                ("$a" ::= V "x" + 91 ;;
                 ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                ("$a" ::= V "x" + 83 ;;
                 "$v" ::= 8 ;;
                 ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                 "q" ::= V "$a" ;;
                 "q$b" ::= V "$a" ;;
                 "q$e" ::= V "$a" + V "$v") ;;
                ("$v" ::= V "g" ;;
                 "$a" ::= V "q" + V "c" ;;
                 ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) ;;
                ("$a" ::= V "x" + 91 ;;
                 ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                "$v" ::= BV.add 8 (V "c") 1 ;;
                "$a" ::= V "x" + 91 ;;
                ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP)) (
              IF (V "m" ==? 6) (
                "id" ::= 66 ;;
                WHEN (V "x" !=? 0) (
                  ("$a" ::= V "x" + 91 ;;
                   ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  ("$a" ::= V "x" + 83 ;;
                   "$v" ::= 8 ;;
                   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                   "q" ::= V "$a" ;;
                   "q$b" ::= V "$a" ;;
                   "q$e" ::= V "$a" + V "$v") ;;
                  ("$v" ::= 6 ;;
                   "$a" ::= V "q" + V "c" ;;
                   ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) ;;
                  ("$a" ::= V "x" + 91 ;;
                   ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  "$v" ::= BV.add 8 (V "c") 1 ;;
                  "$a" ::= V "x" + 91 ;;
                  ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  SKIP)) (
                WHEN (V "m" ==? 7) (
                  (("$a" ::= V "h" + 4 ;;
                    ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
                    "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   "e" ::= BV.band 32 (V "e") 1) ;;
                  IF (V "e" !=? 0) (
                    CALL "id_alu" [V "op"] ;;
                    "id" ::= G "ret_id_alu" ;;
                    WHEN (V "x" !=? 0) (
                      ("$a" ::= V "x" + 91 ;;
                       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                      ("$a" ::= V "x" + 83 ;;
                       "$v" ::= 8 ;;
                       ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                       "q" ::= V "$a" ;;
                       "q$b" ::= V "$a" ;;
                       "q$e" ::= V "$a" + V "$v") ;;
                      ("$v" ::= 3 ;;
                       "$a" ::= V "q" + V "c" ;;
                       ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       SKIP) ;;
                      ("$a" ::= V "x" + 91 ;;
                       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                      "$v" ::= BV.add 8 (V "c") 1 ;;
                      "$a" ::= V "x" + 91 ;;
                      ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                      SKIP)) (
                    IF (BV.band 32 (V "op") 128 ==? 128) ("id" ::= 68) ("id" ::= 67) ;;
                    WHEN (V "x" !=? 0) (
                      ("$a" ::= V "x" + 91 ;;
                       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                      ("$a" ::= V "x" + 83 ;;
                       "$v" ::= 8 ;;
                       ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
                       "q" ::= V "$a" ;;
                       "q$b" ::= V "$a" ;;
                       "q$e" ::= V "$a" + V "$v") ;;
                      ("$v" ::= 7 ;;
                       "$a" ::= V "q" + V "c" ;;
                       ASSERT (V "q$b" <=? V "q" + V "c" &&? V "q" + V "c" + 1 <=? V "q$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       SKIP) ;;
                      ("$a" ::= V "x" + 91 ;;
                       ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                      "$v" ::= BV.add 8 (V "c") 1 ;;
                      "$a" ::= V "x" + 91 ;;
                      ASSERT (V "x$b" <=? V "x" + 91 &&? V "x" + 91 + 1 <=? V "x$e") ;;
                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                      SKIP)))))))))) ;;
  ("$v" ::= V "id" ;;
   "$a" ::= V "o" + 0 ;;
   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  WHEN (V "x" !=? 0) (
    CALL "rg_note" [V "h" + 0, V "h$b", V "h$e", V "x" + 0, V "x$b", V "x$e", V "id", V "op"])

/-- The public ids of a packet-filter instruction set:
up to eight instructions decoded one after the other from the input, as in
task `memsafe_1022`; after each success, the public id of its opcode, and
with the detail option its group and implicit registers (`pf_id`).

The input's first byte: bit 0 the extended mode, bit 1 big-endian input,
bit 2 the detail option. The harness logs what task `memsafe_1022` logs,
then the id, then with the detail option the read and written registers
and the groups. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_nl" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar), ("h_n" : GVar), ("h_i" : GVar), ("h_k" : GVar), ("h_v" : GVar), ("h_empty" : GVar), ("h_h" : GVar), ("h_h$b" : GVar), ("h_h$e" : GVar), ("h_o" : GVar), ("h_o$b" : GVar), ("h_o$e" : GVar), ("h_x" : GVar), ("h_x$b" : GVar), ("h_x$e" : GVar), ("h_r" : GVar), ("h_r$b" : GVar), ("h_r$e" : GVar), ("h_off" : GVar), ("h_cnt" : GVar), ("h_go" : GVar), ("h_s" : GVar), ("h_sel" : GVar), ("h_det" : GVar), ("h_mode" : GVar), ("h_sz" : GVar), ("h_sz$b" : GVar), ("h_sz$e" : GVar), ("h_ss" : GVar), ("h_ss$b" : GVar), ("h_ss$e" : GVar), ("ret_rec_code" : GVar), ("ret_rec_pub" : GVar), ("ret_rec_nargs" : GVar), ("ret_arg_used" : GVar), ("ret_arg_is_r" : GVar), ("ret_arg_is_k" : GVar), ("ret_arg_r" : GVar), ("ret_arg_k" : GVar), ("ret_rec_arg" : GVar), ("ret_rec_arg$b" : GVar), ("ret_rec_arg$e" : GVar), ("ret_spare_r" : GVar), ("ret_spare_r$b" : GVar), ("ret_spare_r$e" : GVar), ("ret_spare_k" : GVar), ("ret_spare_k$b" : GVar), ("ret_spare_k$e" : GVar), ("ret_name_of" : GVar), ("ret_name_of$b" : GVar), ("ret_name_of$e" : GVar), ("f_room" : GVar), ("f_cnt" : GVar), ("f_dst" : GVar), ("f_dst$b" : GVar), ("f_dst$e" : GVar), ("ret_in16" : GVar), ("ret_in32" : GVar), ("ret_dec_load" : GVar), ("ret_dec_store" : GVar), ("ret_dec_alu" : GVar), ("ret_dec_jump" : GVar), ("ret_dec_ret" : GVar), ("ret_dec_misc" : GVar), ("ret_dec_one" : GVar), ("ret_pf_decode" : GVar), ("ret_unit_make" : GVar), ("ret_unit_make$b" : GVar), ("ret_unit_make$e" : GVar), ("ret_take_classic" : GVar), ("ret_take_classic$b" : GVar), ("ret_take_classic$e" : GVar), ("ret_take_wide" : GVar), ("ret_take_wide$b" : GVar), ("ret_take_wide$e" : GVar), ("ret_id_load" : GVar), ("ret_id_store" : GVar), ("ret_id_alu" : GVar), ("ret_id_jump" : GVar)]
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
    (("rec_empty", proc ["r", "r$b", "r$e"] ["$a", "$v"] rec_emptyBody) : PName × Proc),
    (("rec_set_code", proc ["r", "r$b", "r$e", "v"] ["$a", "$v"] rec_set_codeBody) : PName × Proc),
    (("rec_code", proc ["r", "r$b", "r$e"] ["v", "$a", "$v"] rec_codeBody) : PName × Proc),
    (("emit_r", proc ["r", "r$b", "r$e", "v"] ["n", "q", "q$b", "q$e", "o", "o$b", "o$e", "$a", "$v"] emit_rBody) : PName × Proc),
    (("emit_k", proc ["r", "r$b", "r$e", "v"] ["n", "q", "q$b", "q$e", "o", "o$b", "o$e", "$a", "$v"] emit_kBody) : PName × Proc),
    (("in16", proc ["h", "h$b", "h$e", "code", "code$b", "code$e"] ["m", "a", "b", "$a", "$v"] in16Body) : PName × Proc),
    (("in32", proc ["h", "h$b", "h$e", "code", "code$b", "code$e"] ["m", "a", "b", "$a", "$v"] in32Body) : PName × Proc),
    (("unit_make", proc ["n"] ["u", "u$b", "u$e", "$a", "$v"] unit_makeBody) : PName × Proc),
    (("take_classic", proc ["h", "h$b", "h$e", "code", "code$b", "code$e", "n"] ["c", "u", "u$b", "u$e", "$a", "$v"] take_classicBody) : PName × Proc),
    (("take_wide", proc ["h", "h$b", "h$e", "code", "code$b", "code$e", "n"] ["c", "op", "lo", "u", "u$b", "u$e", "$a", "$v"] take_wideBody) : PName × Proc),
    (("dec_load", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["e", "op", "k", "x", "md", "$a", "$v"] dec_loadBody) : PName × Proc),
    (("dec_store", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["e", "op", "k", "x", "$a", "$v"] dec_storeBody) : PName × Proc),
    (("dec_alu", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["e", "op", "k", "x", "c", "$a", "$v"] dec_aluBody) : PName × Proc),
    (("dec_jump", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["e", "op", "k", "x", "t", "$a", "$v"] dec_jumpBody) : PName × Proc),
    (("dec_ret", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["op", "k", "v", "$a", "$v"] dec_retBody) : PName × Proc),
    (("dec_misc", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["op", "v", "$a", "$v"] dec_miscBody) : PName × Proc),
    (("dec_one", proc ["h", "h$b", "h$e", "r", "r$b", "r$e", "u", "u$b", "u$e"] ["op", "c", "e", "o", "o$b", "o$e", "x", "x$b", "x$e", "$a", "$v"] dec_oneBody) : PName × Proc),
    (("pf_decode", proc [("h" : Var), ("h$b" : Var), ("h$e" : Var), ("code" : Var), ("code$b" : Var), ("code$e" : Var), ("n" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("size" : Var), ("size$b" : Var), ("size$e" : Var), ("at" : Var), ("aux" : Var), ("aux$b" : Var), ("aux$e" : Var)] ["e", "s", "u", "u$b", "u$e", "$a", "$v"] pf_decodeBody) : PName × Proc),
    (("id_load", proc ["op"] ["s", "$a", "$v"] id_loadBody) : PName × Proc),
    (("id_store", proc ["op"] ["s", "$a", "$v"] id_storeBody) : PName × Proc),
    (("id_alu", proc ["op"] ["s", "t", "$a", "$v"] id_aluBody) : PName × Proc),
    (("id_jump", proc ["op"] ["s", "$a", "$v"] id_jumpBody) : PName × Proc),
    (("rg_note", proc ["h", "h$b", "h$e", "x", "x$b", "x$e", "id", "op"] ["e", "c", "m", "q", "q$b", "q$e", "$a", "$v"] rg_noteBody) : PName × Proc),
    (("pf_id", proc ["h", "h$b", "h$e", "o", "o$b", "o$e", "op"] ["id", "g", "e", "m", "c", "x", "x$b", "x$e", "q", "q$b", "q$e", "$a", "$v"] pf_idBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T1155
