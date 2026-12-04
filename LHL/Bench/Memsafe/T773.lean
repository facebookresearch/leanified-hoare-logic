/-
  memsafe benchmark `memsafe_773`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T773Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T773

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
   CALL "make_rows" [] ;;
   IF (G "ret_make_rows" ==? 0) (
     G "h_none" ::= 1) (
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
     CALL "alloca" [4 * 32] ;;
     (G "h_seen" ::= G "ret_alloca" + 0 ;;
      G "h_seen$b" ::= G "ret_alloca$b" ;;
      G "h_seen$e" ::= G "ret_alloca$e") ;;
     CALL "memset" [G "h_seen" + 0, G "h_seen$b", G "h_seen$e", 0, 4 * 32] ;;
     (CALL "alloca" [4] ;;
      G "h_hit" ::= G "ret_alloca" + 0 ;;
      G "h_hit$b" ::= G "ret_alloca$b" ;;
      G "h_hit$e" ::= G "ret_alloca$e") ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "h_hit" + 0 ;;
      ASSERT (G "h_hit$b" <=? G "h_hit" + 0 &&? G "h_hit" + 0 + 4 <=? G "h_hit$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     CALL "alloca" [20] ;;
     (G "h_op" ::= G "ret_alloca" + 0 ;;
      G "h_op$b" ::= G "ret_alloca$b" ;;
      G "h_op$e" ::= G "ret_alloca$e") ;;
     CALL "alloca" [20] ;;
     (G "h_cl" ::= G "ret_alloca" + 0 ;;
      G "h_cl$b" ::= G "ret_alloca$b" ;;
      G "h_cl$e" ::= G "ret_alloca$e") ;;
     (CALL "alloca" [4] ;;
      G "h_li" ::= G "ret_alloca" + 0 ;;
      G "h_li$b" ::= G "ret_alloca$b" ;;
      G "h_li$e" ::= G "ret_alloca$e") ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "h_li" + 0 ;;
      ASSERT (G "h_li$b" <=? G "h_li" + 0 &&? G "h_li" + 0 + 4 <=? G "h_li$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$a" ::= G "h_li" + 0 ;;
      ASSERT (G "h_li$b" <=? G "h_li" + 0 &&? G "h_li" + 0 + 4 <=? G "h_li$e") ;;
      G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHILE (G "h_c" <? G "h_nrows") (
       ("$a" ::= G "h_li" + 0 ;;
        ASSERT (G "h_li$b" <=? G "h_li" + 0 &&? G "h_li" + 0 + 4 <=? G "h_li$e") ;;
        G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       (G "h_row" ::= G "h_rows" + 8 * G "h_c" ;;
        G "h_row$b" ::= G "h_rows$b" ;;
        G "h_row$e" ::= G "h_rows$e") ;;
       ("$a" ::= G "h_row" + 0 ;;
        ASSERT (G "h_row$b" <=? G "h_row" + 0 &&? G "h_row" + 0 + 4 <=? G "h_row$e") ;;
        G "h_p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$a" ::= G "h_row" + 4 ;;
        ASSERT (G "h_row$b" <=? G "h_row" + 4 &&? G "h_row" + 4 + 4 <=? G "h_row$e") ;;
        G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHILE (G "h_p" <? G "h_e") (
         ("$a" ::= G "$in" + G "h_p" ;;
          ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
          G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (G "h_c" !=? 96) (
           G "h_p" ::= BV.add 32 (G "h_p") 1) (
           ("$a" ::= G "h_li" + 0 ;;
            ASSERT (G "h_li$b" <=? G "h_li" + 0 &&? G "h_li" + 0 + 4 <=? G "h_li$e") ;;
            G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           CALL "tick_span" [(G "h_cx" + 0 : Expr), (G "h_cx$b" : Expr), (G "h_cx$e" : Expr), (G "h_row" + 0 : Expr), (G "h_row$b" : Expr), (G "h_row$e" : Expr), (BV.sub 32 (G "h_nrows") (G "h_c") : Expr), (G "h_p" : Expr), (G "h_op" + 0 : Expr), (G "h_op$b" : Expr), (G "h_op$e" : Expr), (G "h_cl" + 0 : Expr), (G "h_cl$b" : Expr), (G "h_cl$e" : Expr), (G "h_seen" + 0 : Expr), (G "h_seen$b" : Expr), (G "h_seen$e" : Expr), (G "h_hit" + 0 : Expr), (G "h_hit$b" : Expr), (G "h_hit$e" : Expr)] ;;
           G "h_r" ::= G "ret_tick_span" ;;
           G "h_count" ::= BV.add 32 (G "h_count") 1 ;;
           G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_r")) ;;
           ("$a" ::= G "h_op" + 4 ;;
            ASSERT (G "h_op$b" <=? G "h_op" + 4 &&? G "h_op" + 4 + 4 <=? G "h_op$e") ;;
            G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
           IF (G "h_r" !=? 0) (
             ("$a" ::= G "h_op" + 0 ;;
              ASSERT (G "h_op$b" <=? G "h_op" + 0 &&? G "h_op" + 0 + 4 <=? G "h_op$e") ;;
              G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
             ("$a" ::= G "h_cl" + 0 ;;
              ASSERT (G "h_cl$b" <=? G "h_cl" + 0 &&? G "h_cl" + 0 + 4 <=? G "h_cl$e") ;;
              G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
             ("$a" ::= G "h_cl" + 4 ;;
              ASSERT (G "h_cl$b" <=? G "h_cl" + 4 &&? G "h_cl" + 4 + 4 <=? G "h_cl$e") ;;
              G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
             ("$a" ::= G "h_cl" + 4 ;;
              ASSERT (G "h_cl$b" <=? G "h_cl" + 4 &&? G "h_cl" + 4 + 4 <=? G "h_cl$e") ;;
              G "h_p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             ("$a" ::= G "h_row" + 4 ;;
              ASSERT (G "h_row$b" <=? G "h_row" + 4 &&? G "h_row" + 4 + 4 <=? G "h_row$e") ;;
              G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHEN (G "h_e" <? G "h_p") (
               CALL "row_find" [G "h_p", G "h_rows" + 0, G "h_rows$b", G "h_rows$e", G "h_nrows", G "h_li" + 0, G "h_li$b", G "h_li$e"] ;;
               G "h_row" ::= G "ret_row_find" + 0 ;;
               G "h_row$b" ::= G "ret_row_find$b" ;;
               G "h_row$e" ::= G "ret_row_find$e")) (
             "$a" ::= G "h_op" + 4 ;;
             ASSERT (G "h_op$b" <=? G "h_op" + 4 &&? G "h_op" + 4 + 4 <=? G "h_op$e") ;;
             G "h_p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0))))) ;;
         "$a" ::= G "h_row" + 4 ;;
         ASSERT (G "h_row$b" <=? G "h_row" + 4 &&? G "h_row" + 4 + 4 <=? G "h_row$e") ;;
         G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$a" ::= G "h_li" + 0 ;;
        ASSERT (G "h_li$b" <=? G "h_li" + 0 &&? G "h_li" + 0 + 4 <=? G "h_li$e") ;;
        G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$v" ::= BV.add 32 (G "h_c") 1 ;;
        "$a" ::= G "h_li" + 0 ;;
        ASSERT (G "h_li$b" <=? G "h_li" + 0 &&? G "h_li" + 0 + 4 <=? G "h_li$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       "$a" ::= G "h_li" + 0 ;;
       ASSERT (G "h_li$b" <=? G "h_li" + 0 &&? G "h_li" + 0 + 4 <=? G "h_li$e") ;;
       G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))))) ;;
  G "stk_top" ::= V "$sp"

def tick_spanBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "ob" ::= V "first" ;;
  "sp_a" ::= 0 ;;
  "eol_a" ::= 0 ;;
  "sp_b" ::= 0 ;;
  "eol_b" ::= 0 ;;
  "only" ::= 1 ;;
  "li" ::= 0 ;;
  ("$a" ::= V "rows" + 4 ;;
   ASSERT (V "rows$b" <=? V "rows" + 4 &&? V "rows" + 4 + 4 <=? V "rows$e") ;;
   "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "oe" ::= V "ob" ;;
  ("go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     IF (V "oe" <? V "tsz") (
       ("$a" ::= V "txt" + V "oe" ;;
        ASSERT (V "txt$b" <=? V "txt" + V "oe" &&? V "txt" + V "oe" + 1 <=? V "txt$e") ;;
        "a" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "a" ==? 96) ("oe" ::= BV.add 32 (V "oe") 1) ("go" ::= 0)) (
       "go" ::= 0))) ;;
  WHEN (V "oe" <? V "e") (
    ("$a" ::= V "txt" + V "oe" ;;
     ASSERT (V "txt$b" <=? V "txt" + V "oe" &&? V "txt" + V "oe" + 1 <=? V "txt$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "a" ==? 32) ("sp_a" ::= 1)) ;;
  WHEN (V "oe" ==? V "e") ("eol_a" ::= 1) ;;
  ("$v" ::= V "oe" ;;
   "$a" ::= V "op" + 4 ;;
   ASSERT (V "op$b" <=? V "op" + 4 &&? V "op" + 4 + 4 <=? V "op$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "len" ::= BV.sub 32 (V "oe") (V "ob") ;;
  WHEN (V "len" >? 32) (
    G "ret_tick_span" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "seen" + 4 * BV.sub 32 (V "len") 1 ;;
   ASSERT (V "seen$b" <=? V "seen" + 4 * BV.sub 32 (V "len") 1 &&? V "seen" + 4 * BV.sub 32 (V "len") 1 + 4 <=? V "seen$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$a" ::= V "rows" + (8 * BV.sub 32 (V "nrows") 1 + 4) ;;
   ASSERT (V "rows$b" <=? V "rows" + (8 * BV.sub 32 (V "nrows") 1 + 4) &&? V "rows" + (8 * BV.sub 32 (V "nrows") 1 + 4) + 4 <=? V "rows$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "y" <=? V "x") (
    G "ret_tick_span" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "p_hit_end" + 0 ;;
   ASSERT (V "p_hit_end$b" <=? V "p_hit_end" + 0 &&? V "p_hit_end" + 0 + 4 <=? V "p_hit_end$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "y" !=? 0) (
    ("$a" ::= V "seen" + 4 * BV.sub 32 (V "len") 1 ;;
     ASSERT (V "seen$b" <=? V "seen" + 4 * BV.sub 32 (V "len") 1 &&? V "seen" + 4 * BV.sub 32 (V "len") 1 + 4 <=? V "seen$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "x" <? V "oe") (
      G "ret_tick_span" ::= 0 ;;
      RET)) ;;
  "cb" ::= V "oe" ;;
  "ce" ::= V "oe" ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    "x" ::= 1 ;;
    WHILE (V "x" ==? 1) (
      IF (V "cb" <? V "e") (
        ("$a" ::= V "txt" + V "cb" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "cb" &&? V "txt" + V "cb" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "a" !=? 96) (
          ("$a" ::= V "txt" + V "cb" ;;
           ASSERT (V "txt$b" <=? V "txt" + V "cb" &&? V "txt" + V "cb" + 1 <=? V "txt$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "a" !=? 32) ("only" ::= 0) ;;
          "cb" ::= BV.add 32 (V "cb") 1) (
          "x" ::= 0)) (
        "x" ::= 0)) ;;
    "ce" ::= V "cb" ;;
    "x" ::= 1 ;;
    WHILE (V "x" ==? 1) (
      IF (V "ce" <? V "e") (
        ("$a" ::= V "txt" + V "ce" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "ce" &&? V "txt" + V "ce" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "a" ==? 96) ("ce" ::= BV.add 32 (V "ce") 1) ("x" ::= 0)) (
        "x" ::= 0)) ;;
    IF (BV.sub 32 (V "ce") (V "cb") ==? V "len") (
      ("$a" ::= V "rows" + 8 * V "li" ;;
       ASSERT (V "rows$b" <=? V "rows" + 8 * V "li" &&? V "rows" + 8 * V "li" + 4 <=? V "rows$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "y" <? V "cb") (
        ("$a" ::= V "txt" + BV.sub 32 (V "cb") 1 ;;
         ASSERT (V "txt$b" <=? V "txt" + BV.sub 32 (V "cb") 1 &&? V "txt" + BV.sub 32 (V "cb") 1 + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "a" ==? 32) ("sp_b" ::= 1)) ;;
      ("$a" ::= V "rows" + 8 * V "li" ;;
       ASSERT (V "rows$b" <=? V "rows" + 8 * V "li" &&? V "rows" + 8 * V "li" + 4 <=? V "rows$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "cb" ==? V "y") ("eol_b" ::= 1) ;;
      "go" ::= 0) (
      WHEN (BV.sub 32 (V "ce") (V "cb") >? 0) (
        "only" ::= 0 ;;
        WHEN (BV.sub 32 (V "ce") (V "cb") <? 32) (
          ("$a" ::= V "seen" + 4 * BV.sub 32 (BV.sub 32 (V "ce") (V "cb")) 1 ;;
           ASSERT (V "seen$b" <=? V "seen" + 4 * BV.sub 32 (BV.sub 32 (V "ce") (V "cb")) 1 &&? V "seen" + 4 * BV.sub 32 (BV.sub 32 (V "ce") (V "cb")) 1 + 4 <=? V "seen$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHEN (V "x" <? V "cb") (
            "$v" ::= V "cb" ;;
            "$a" ::= V "seen" + 4 * BV.sub 32 (BV.sub 32 (V "ce") (V "cb")) 1 ;;
            ASSERT (V "seen$b" <=? V "seen" + 4 * BV.sub 32 (BV.sub 32 (V "ce") (V "cb")) 1 &&? V "seen" + 4 * BV.sub 32 (BV.sub 32 (V "ce") (V "cb")) 1 + 4 <=? V "seen$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP))) ;;
      IF (V "e" <=? V "ce") (
        "li" ::= BV.add 32 (V "li") 1 ;;
        WHEN (V "nrows" <=? V "li") (
          ("$v" ::= 1 ;;
           "$a" ::= V "p_hit_end" + 0 ;;
           ASSERT (V "p_hit_end$b" <=? V "p_hit_end" + 0 &&? V "p_hit_end" + 0 + 4 <=? V "p_hit_end$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          G "ret_tick_span" ::= 0 ;;
          RET) ;;
        ("$a" ::= V "rows" + (8 * V "li" + 4) ;;
         ASSERT (V "rows$b" <=? V "rows" + (8 * V "li" + 4) &&? V "rows" + (8 * V "li" + 4) + 4 <=? V "rows$e") ;;
         "e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "$a" ::= V "rows" + 8 * V "li" ;;
        ASSERT (V "rows$b" <=? V "rows" + 8 * V "li" &&? V "rows" + 8 * V "li" + 4 <=? V "rows$e") ;;
        "cb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) (
        "cb" ::= V "ce"))) ;;
  WHEN (V "only" ==? 0 &&? (V "sp_a" ==? 1 ||? V "eol_a" ==? 1) &&? (V "sp_b" ==? 1 ||? V "eol_b" ==? 1)) (
    IF (V "sp_a" ==? 1) (
      "oe" ::= BV.add 32 (V "oe") 1) (
      "$a" ::= V "rows" + 8 ;;
      ASSERT (V "rows$b" <=? V "rows" + 8 &&? V "rows" + 8 + 4 <=? V "rows$e") ;;
      "oe" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    IF (V "sp_b" ==? 1) (
      "cb" ::= BV.sub 32 (V "cb") 1) (
      ("$a" ::= V "rows" + (8 * BV.sub 32 (V "li") 1 + 4) ;;
       ASSERT (V "rows$b" <=? V "rows" + (8 * BV.sub 32 (V "li") 1 + 4) &&? V "rows" + (8 * BV.sub 32 (V "li") 1 + 4) + 4 <=? V "rows$e") ;;
       "cb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "go" ::= 1 ;;
      WHILE (V "go" ==? 1) (
        IF (V "cb" <? V "tsz") (
          ("$a" ::= V "txt" + V "cb" ;;
           ASSERT (V "txt$b" <=? V "txt" + V "cb" &&? V "txt" + V "cb" + 1 <=? V "txt$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "a" ==? 32 ||? V "a" ==? 9) ("cb" ::= BV.add 32 (V "cb") 1) ("go" ::= 0)) (
          "go" ::= 0)))) ;;
  ("$v" ::= 96 ;;
   "$a" ::= V "op" + 16 ;;
   ASSERT (V "op$b" <=? V "op" + 16 &&? V "op" + 16 + 1 <=? V "op$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= V "ob" ;;
   "$a" ::= V "op" + 0 ;;
   ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 4 <=? V "op$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "oe" ;;
   "$a" ::= V "op" + 4 ;;
   ASSERT (V "op$b" <=? V "op" + 4 &&? V "op" + 4 + 4 <=? V "op$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "op" + 17 ;;
   ASSERT (V "op$b" <=? V "op" + 17 &&? V "op" + 17 + 1 <=? V "op$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 96 ;;
   "$a" ::= V "cl" + 16 ;;
   ASSERT (V "cl$b" <=? V "cl" + 16 &&? V "cl" + 16 + 1 <=? V "cl$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= V "cb" ;;
   "$a" ::= V "cl" + 0 ;;
   ASSERT (V "cl$b" <=? V "cl" + 0 &&? V "cl" + 0 + 4 <=? V "cl$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "ce" ;;
   "$a" ::= V "cl" + 4 ;;
   ASSERT (V "cl$b" <=? V "cl" + 4 &&? V "cl" + 4 + 4 <=? V "cl$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "cl" + 17 ;;
   ASSERT (V "cl$b" <=? V "cl" + 17 &&? V "cl" + 17 + 1 <=? V "cl$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_tick_span" ::= 1 ;;
  RET

def row_findBody : Cmd :=
  "lo" ::= 0 ;;
  "hi" ::= BV.sub 32 (V "nrows") 1 ;;
  WHILE (V "lo" <=? V "hi") (
    "mid" ::= BV.udiv 32 (BV.add 32 (V "lo") (V "hi")) 2 ;;
    ("row" ::= V "rows" + 8 * V "mid" ;;
     "row$b" ::= V "rows$b" ;;
     "row$e" ::= V "rows$e") ;;
    ("$a" ::= V "row" + 0 ;;
     ASSERT (V "row$b" <=? V "row" + 0 &&? V "row" + 0 + 4 <=? V "row$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    IF (V "o" <? V "x") (
      IF (V "hi" ==? 0) (
        "x" ::= 1) (
        ("$a" ::= V "rows" + (8 * BV.sub 32 (V "hi") 1 + 4) ;;
         ASSERT (V "rows$b" <=? V "rows" + (8 * BV.sub 32 (V "hi") 1 + 4) &&? V "rows" + (8 * BV.sub 32 (V "hi") 1 + 4) + 4 <=? V "rows$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        IF (V "x" <? V "o") ("x" ::= 1) ("x" ::= 0)) ;;
      WHEN (V "x" ==? 1) (
        WHEN (V "p_index" !=? 0) (
          "$v" ::= V "mid" ;;
          "$a" ::= V "p_index" + 0 ;;
          ASSERT (V "p_index$b" <=? V "p_index" + 0 &&? V "p_index" + 0 + 4 <=? V "p_index$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
        (G "ret_row_find" ::= V "row" + 0 ;;
         G "ret_row_find$b" ::= V "row$b" ;;
         G "ret_row_find$e" ::= V "row$e") ;;
        RET) ;;
      "hi" ::= BV.sub 32 (V "mid") 1) (
      ("$a" ::= V "row" + 4 ;;
       ASSERT (V "row$b" <=? V "row" + 4 &&? V "row" + 4 + 4 <=? V "row$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      IF (V "x" <? V "o") (
        "lo" ::= BV.add 32 (V "mid") 1) (
        WHEN (V "p_index" !=? 0) (
          "$v" ::= V "mid" ;;
          "$a" ::= V "p_index" + 0 ;;
          ASSERT (V "p_index$b" <=? V "p_index" + 0 &&? V "p_index" + 0 + 4 <=? V "p_index$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
        (G "ret_row_find" ::= V "row" + 0 ;;
         G "ret_row_find$b" ::= V "row$b" ;;
         G "ret_row_find$e" ::= V "row$e") ;;
        RET))) ;;
  G "ret_row_find" ::= 0 ;;
  G "ret_row_find$b" ::= 0 ;;
  G "ret_row_find$e" ::= 0

def make_rowsBody : Cmd :=
  "k" ::= 0 ;;
  "o" ::= 0 ;;
  WHILE (V "o" <? G "$n") (
    CALL "row_end" [V "o"] ;;
    "e" ::= G "ret_row_end" ;;
    WHEN (V "o" <? V "e") ("k" ::= V "k" + 1) ;;
    "o" ::= V "e" + 1) ;;
  WHEN (V "k" ==? 0) (
    G "ret_make_rows" ::= 0 ;;
    RET) ;;
  CALL "malloc" [8 * V "k"] ;;
  (G "h_rows" ::= G "ret_malloc" + 0 ;;
   G "h_rows$b" ::= G "ret_malloc$b" ;;
   G "h_rows$e" ::= G "ret_malloc$e") ;;
  G "h_nrows" ::= 0 ;;
  "o" ::= 0 ;;
  WHILE (V "o" <? G "$n") (
    CALL "row_end" [V "o"] ;;
    "e" ::= G "ret_row_end" ;;
    WHEN (V "o" <? V "e") (
      ("$v" ::= V "o" ;;
       "$a" ::= G "h_rows" + 8 * G "h_nrows" ;;
       ASSERT (G "h_rows$b" <=? G "h_rows" + 8 * G "h_nrows" &&? G "h_rows" + 8 * G "h_nrows" + 4 <=? G "h_rows$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$v" ::= V "e" ;;
       "$a" ::= G "h_rows" + (8 * G "h_nrows" + 4) ;;
       ASSERT (G "h_rows$b" <=? G "h_rows" + (8 * G "h_nrows" + 4) &&? G "h_rows" + (8 * G "h_nrows" + 4) + 4 <=? G "h_rows$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      G "h_nrows" ::= G "h_nrows" + 1) ;;
    "o" ::= V "e" + 1) ;;
  G "ret_make_rows" ::= 1 ;;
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

/-- Backtick spans over lines: `tick_span(cx, rows, nrows, first, op, cl, seen,
p_hit_end)` measures the run of backticks at `first` (on `first`'s line,
the first of `rows`), writes its end to the record `op` even on failure,
and, for a run of at most 32, looks for a closing run of the same length on
this line or the following ones. `seen` is an array of 32 offsets: entry
`len - 1` remembers the last position where a run of length `len` was seen
and not used, so that a run known to have no closer fails at once;
`*p_hit_end` records that a search reached the last line. On success one
space or line break inside each end may be dropped from the span, and the
opening and closing records are filled. A record is `{ uint32 from, to;
int32 prev, next; char ch; uint8 bits; }` (20 bytes). `row_find(o, rows,
nrows, p_index)` is a binary search for the line holding `o` (or the next
one after a gap); `nrows` and the indices are 32-bit unsigned. The harness
walks the lines; at every backtick it calls `tick_span` with a zeroed local
array of 32 offsets and a flag shared over the text, then resumes after the
closing run (looking its line up when it lies on a later line) or after the
opening run. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_hash" : GVar), ("h_count" : GVar), ("h_off" : GVar), ("h_e" : GVar), ("h_c" : GVar), ("h_r" : GVar), ("ret_row_end" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("h_cx" : GVar), ("h_cx$b" : GVar), ("h_cx$e" : GVar), ("h_nrows" : GVar), ("h_none" : GVar), ("ret_make_rows" : GVar), ("h_rows" : GVar), ("h_rows$b" : GVar), ("h_rows$e" : GVar), ("ret_tick_span" : GVar), ("h_p" : GVar), ("ret_row_find" : GVar), ("ret_row_find$b" : GVar), ("ret_row_find$e" : GVar), ("h_seen" : GVar), ("h_seen$b" : GVar), ("h_seen$e" : GVar), ("h_hit" : GVar), ("h_hit$b" : GVar), ("h_hit$e" : GVar), ("h_op" : GVar), ("h_op$b" : GVar), ("h_op$e" : GVar), ("h_cl" : GVar), ("h_cl$b" : GVar), ("h_cl$e" : GVar), ("h_li" : GVar), ("h_li$b" : GVar), ("h_li$e" : GVar), ("h_row" : GVar), ("h_row$b" : GVar), ("h_row$e" : GVar)]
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
    (("tick_span", proc [("cx" : Var), ("cx$b" : Var), ("cx$e" : Var), ("rows" : Var), ("rows$b" : Var), ("rows$e" : Var), ("nrows" : Var), ("first" : Var), ("op" : Var), ("op$b" : Var), ("op$e" : Var), ("cl" : Var), ("cl$b" : Var), ("cl$e" : Var), ("seen" : Var), ("seen$b" : Var), ("seen$e" : Var), ("p_hit_end" : Var), ("p_hit_end$b" : Var), ("p_hit_end$e" : Var)] [("txt" : Var), ("txt$b" : Var), ("txt$e" : Var), ("tsz" : Var), ("ob" : Var), ("oe" : Var), ("cb" : Var), ("ce" : Var), ("len" : Var), ("e" : Var), ("a" : Var), ("x" : Var), ("y" : Var), ("li" : Var), ("go" : Var), ("sp_a" : Var), ("eol_a" : Var), ("sp_b" : Var), ("eol_b" : Var), ("only" : Var), ("$a" : Var), ("$v" : Var)] tick_spanBody) : PName × Proc),
    (("row_find", proc ["o", "rows", "rows$b", "rows$e", "nrows", "p_index", "p_index$b", "p_index$e"] ["lo", "hi", "mid", "x", "row", "row$b", "row$e", "$a", "$v"] row_findBody) : PName × Proc),
    (("make_rows", proc [] ["o", "e", "k", "$a", "$v"] make_rowsBody) : PName × Proc),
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
  (σ.gv "$n" < 2 ^ 32) ∧ 1 + 9 * σ.gv "$n" + 4096 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T773
