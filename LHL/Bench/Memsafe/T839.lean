/-
  memsafe benchmark `memsafe_839`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T839Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T839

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
   IF (G "$n" <? 3) (
     G "h_kind" ::= 0) (
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= G "$in" + 1 ;;
      ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
      G "h_x" ::= A "mem" (V "$a") + 256 * 0) ;;
     G "h_size" ::= G "h_b" + BV.band 8 (G "h_x") 7 * 256 ;;
     CALL "malloc" [G "h_size" + 16] ;;
     (G "h_mem" ::= G "ret_malloc" + 0 ;;
      G "h_mem$b" ::= G "ret_malloc$b" ;;
      G "h_mem$e" ::= G "ret_malloc$e") ;;
     CALL "alloca" [32] ;;
     (G "h_alc" ::= G "ret_alloca" + 0 ;;
      G "h_alc$b" ::= G "ret_alloca$b" ;;
      G "h_alc$e" ::= G "ret_alloca$e") ;;
     ("$a" ::= G "$in" + 2 ;;
      ASSERT (G "$in$b" <=? G "$in" + 2 &&? G "$in" + 2 + 1 <=? G "$in$e") ;;
      G "h_x" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "arena_init" [G "h_alc" + 0, G "h_alc$b", G "h_alc$e", G "h_mem" + BV.band 8 (G "h_x") 15, G "h_mem$b", G "h_mem$e", G "h_size"] ;;
     IF (G "ret_arena_init" ==? 0) (
       G "h_kind" ::= 1) (
       G "h_kind" ::= 2 ;;
       CALL "alloca" [64] ;;
       (G "h_slot" ::= G "ret_alloca" + 0 ;;
        G "h_slot$b" ::= G "ret_alloca$b" ;;
        G "h_slot$e" ::= G "ret_alloca$e") ;;
       CALL "memset" [G "h_slot" + 0, G "h_slot$b", G "h_slot$e", 0, 64] ;;
       G "h_h" ::= 0 ;;
       G "h_ops" ::= 0 ;;
       G "h_i" ::= 3 ;;
       G "h_go" ::= 1 ;;
       WHILE (G "h_go" ==? 1 &&? G "h_i" <? G "$n") (
         ("$a" ::= G "$in" + G "h_i" ;;
          ASSERT (G "$in$b" <=? G "$in" + G "h_i" &&? G "$in" + G "h_i" + 1 <=? G "$in$e") ;;
          G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
         G "h_op" ::= BV.band 8 (G "h_b") 3 ;;
         IF (G "h_op" ==? 2) (
           G "h_k" ::= BV.band 8 (BV.lshr 8 (G "h_b") 2) 7 ;;
           G "h_i" ::= G "h_i" + 1 ;;
           ("$a" ::= G "h_slot" + 8 * G "h_k" ;;
            ASSERT (G "h_slot$b" <=? G "h_slot" + 8 * G "h_k" &&? G "h_slot" + 8 * G "h_k" + 8 <=? G "h_slot$e") ;;
            G "h_p" ::= A "mem" (V "$a") ;;
            G "h_p$b" ::= A "mbase" (V "$a") ;;
            G "h_p$e" ::= A "mend" (V "$a")) ;;
           WHEN (G "h_p" !=? 0) (
             (("$a" ::= G "h_alc" + 16 ;;
               ASSERT (G "h_alc$b" <=? G "h_alc" + 16 &&? G "h_alc" + 16 + 8 <=? G "h_alc$e") ;;
               G "h_fn" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              "$a" ::= G "h_alc" + 24 ;;
              ASSERT (G "h_alc$b" <=? G "h_alc" + 24 &&? G "h_alc" + 24 + 8 <=? G "h_alc$e") ;;
              G "h_cx" ::= A "mem" (V "$a") ;;
              G "h_cx$b" ::= A "mbase" (V "$a") ;;
              G "h_cx$e" ::= A "mend" (V "$a")) ;;
             IF (G "h_fn" ==? 6) (
               CALL "arena_put" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_p" + 0, G "h_p$b", G "h_p$e"]) (
               FAIL) ;;
             (G "h_q" ::= 0 ;;
              G "h_q$b" ::= 0 ;;
              G "h_q$e" ::= 0) ;;
             "$v" ::= G "h_q" ;;
             "$a" ::= G "h_slot" + 8 * G "h_k" ;;
             ASSERT (G "h_slot$b" <=? G "h_slot" + 8 * G "h_k" &&? G "h_slot" + 8 * G "h_k" + 8 <=? G "h_slot$e") ;;
             "mbase"⟦V "$a"⟧ ::= G "h_q$b" ;;
             "mend"⟦V "$a"⟧ ::= G "h_q$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
           G "h_ops" ::= BV.add 32 (G "h_ops") 1) (
           IF (G "$n" <=? G "h_i" + 1) (
             G "h_go" ::= 0) (
             ("$a" ::= G "$in" + (G "h_i" + 1) ;;
              ASSERT (G "$in$b" <=? G "$in" + (G "h_i" + 1) &&? G "$in" + (G "h_i" + 1) + 1 <=? G "$in$e") ;;
              G "h_x" ::= A "mem" (V "$a") + 256 * 0) ;;
             IF (G "h_op" ==? 3) (
               G "h_k" ::= BV.band 8 (BV.lshr 8 (G "h_b") 2) 7 ;;
               G "h_sz" ::= G "h_x" + BV.band 8 (BV.lshr 8 (G "h_b") 5) 3 * 256 ;;
               G "h_i" ::= G "h_i" + 2 ;;
               ("$a" ::= G "h_slot" + 8 * G "h_k" ;;
                ASSERT (G "h_slot$b" <=? G "h_slot" + 8 * G "h_k" &&? G "h_slot" + 8 * G "h_k" + 8 <=? G "h_slot$e") ;;
                G "h_p" ::= A "mem" (V "$a") ;;
                G "h_p$b" ::= A "mbase" (V "$a") ;;
                G "h_p$e" ::= A "mend" (V "$a")) ;;
               WHEN (G "h_p" !=? 0) (
                 (("$a" ::= G "h_alc" + 8 ;;
                   ASSERT (G "h_alc$b" <=? G "h_alc" + 8 &&? G "h_alc" + 8 + 8 <=? G "h_alc$e") ;;
                   G "h_fn" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                  "$a" ::= G "h_alc" + 24 ;;
                  ASSERT (G "h_alc$b" <=? G "h_alc" + 24 &&? G "h_alc" + 24 + 8 <=? G "h_alc$e") ;;
                  G "h_cx" ::= A "mem" (V "$a") ;;
                  G "h_cx$b" ::= A "mbase" (V "$a") ;;
                  G "h_cx$e" ::= A "mend" (V "$a")) ;;
                 IF (G "h_fn" ==? 5) (
                   CALL "arena_resize" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_p" + 0, G "h_p$b", G "h_p$e", G "h_sz"]) (
                   FAIL) ;;
                 (G "h_q" ::= G "ret_arena_resize" + 0 ;;
                  G "h_q$b" ::= G "ret_arena_resize$b" ;;
                  G "h_q$e" ::= G "ret_arena_resize$e") ;;
                 IF (G "h_q" ==? 0) (
                   G "h_h" ::= BV.add 32 (BV.mul 32 (G "h_h") 31) 65535) (
                   G "h_h" ::= BV.add 32 (BV.mul 32 (G "h_h") 31) (BV.cast 32 (G "h_q" - G "h_mem"))) ;;
                 WHEN (G "h_q" !=? 0) (
                   CALL "memset" [G "h_q" + 0, G "h_q$b", G "h_q$e", 90, G "h_sz"] ;;
                   "$v" ::= G "h_q" ;;
                   "$a" ::= G "h_slot" + 8 * G "h_k" ;;
                   ASSERT (G "h_slot$b" <=? G "h_slot" + 8 * G "h_k" &&? G "h_slot" + 8 * G "h_k" + 8 <=? G "h_slot$e") ;;
                   "mbase"⟦V "$a"⟧ ::= G "h_q$b" ;;
                   "mend"⟦V "$a"⟧ ::= G "h_q$e" ;;
                   "mem"⟦V "$a"⟧ ::= V "$v" ;;
                   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                   SKIP))) (
               G "h_sz" ::= G "h_x" + BV.band 8 (BV.lshr 8 (G "h_b") 2) 3 * 256 ;;
               G "h_i" ::= G "h_i" + 2 ;;
               (("$a" ::= G "h_alc" + 0 ;;
                 ASSERT (G "h_alc$b" <=? G "h_alc" + 0 &&? G "h_alc" + 0 + 8 <=? G "h_alc$e") ;;
                 G "h_fn" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                "$a" ::= G "h_alc" + 24 ;;
                ASSERT (G "h_alc$b" <=? G "h_alc" + 24 &&? G "h_alc" + 24 + 8 <=? G "h_alc$e") ;;
                G "h_cx" ::= A "mem" (V "$a") ;;
                G "h_cx$b" ::= A "mbase" (V "$a") ;;
                G "h_cx$e" ::= A "mend" (V "$a")) ;;
               IF (G "h_fn" ==? 4) (
                 CALL "arena_get" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_sz"]) (
                 FAIL) ;;
               (G "h_q" ::= G "ret_arena_get" + 0 ;;
                G "h_q$b" ::= G "ret_arena_get$b" ;;
                G "h_q$e" ::= G "ret_arena_get$e") ;;
               IF (G "h_q" ==? 0) (
                 G "h_h" ::= BV.add 32 (BV.mul 32 (G "h_h") 31) 65535) (
                 G "h_h" ::= BV.add 32 (BV.mul 32 (G "h_h") 31) (BV.cast 32 (G "h_q" - G "h_mem"))) ;;
               WHEN (G "h_q" !=? 0) (
                 CALL "memset" [G "h_q" + 0, G "h_q$b", G "h_q$e", 165, G "h_sz"] ;;
                 G "h_k" ::= 0 ;;
                 WHILE (G "h_k" <? 8) (
                   ("$a" ::= G "h_slot" + 8 * G "h_k" ;;
                    ASSERT (G "h_slot$b" <=? G "h_slot" + 8 * G "h_k" &&? G "h_slot" + 8 * G "h_k" + 8 <=? G "h_slot$e") ;;
                    G "h_p" ::= A "mem" (V "$a") ;;
                    G "h_p$b" ::= A "mbase" (V "$a") ;;
                    G "h_p$e" ::= A "mend" (V "$a")) ;;
                   IF (G "h_p" ==? 0) (
                     ("$v" ::= G "h_q" ;;
                      "$a" ::= G "h_slot" + 8 * G "h_k" ;;
                      ASSERT (G "h_slot$b" <=? G "h_slot" + 8 * G "h_k" &&? G "h_slot" + 8 * G "h_k" + 8 <=? G "h_slot$e") ;;
                      "mbase"⟦V "$a"⟧ ::= G "h_q$b" ;;
                      "mend"⟦V "$a"⟧ ::= G "h_q$e" ;;
                      "mem"⟦V "$a"⟧ ::= V "$v" ;;
                      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                      SKIP) ;;
                     G "h_k" ::= 8) (
                     G "h_k" ::= G "h_k" + 1)))) ;;
             G "h_ops" ::= BV.add 32 (G "h_ops") 1)))))) ;;
  G "stk_top" ::= V "$sp"

def ceil_toBody : Cmd :=
  IF (BV.band 64 (V "unit") (BV.sub 64 (V "unit") 1) ==? 0) (
    G "ret_ceil_to" ::= BV.band 64 (BV.add 64 (V "size") (BV.sub 64 (V "unit") 1)) (BV.compl 64 (BV.sub 64 (V "unit") 1)) ;;
    RET) (
    G "ret_ceil_to" ::= BV.sub 64 (BV.sub 64 (BV.add 64 (V "size") (V "unit")) (BV.urem 64 (BV.sub 64 (BV.add 64 (V "size") (V "unit")) 1) (V "unit"))) 1 ;;
    RET)

def arena_getBody : Cmd :=
  ("prv" ::= 0 ;;
   "prv$b" ::= 0 ;;
   "prv$e" ::= 0) ;;
  ("$a" ::= V "ctx" + 8 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
   "cur" ::= A "mem" (V "$a") ;;
   "cur$b" ::= A "mbase" (V "$a") ;;
   "cur$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 8 <=? V "ctx$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "size" ==? 0 ||? V "x" <=? V "size") (
    ("t" ::= 0 ;;
     "t$b" ::= 0 ;;
     "t$e" ::= 0) ;;
    (G "ret_arena_get" ::= V "t" + 0 ;;
     G "ret_arena_get$b" ::= V "t$b" ;;
     G "ret_arena_get$e" ::= V "t$e") ;;
    RET) ;;
  CALL "ceil_to" [V "size", 16] ;;
  "size" ::= BV.add 64 (G "ret_ceil_to") 16 ;;
  WHILE (V "cur" !=? 0) (
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    IF (V "x" <? V "size") (
      ("prv" ::= V "cur" + 0 ;;
       "prv$b" ::= V "cur$b" ;;
       "prv$e" ::= V "cur$e") ;;
      "$a" ::= V "cur" + 8 ;;
      ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
      "cur" ::= A "mem" (V "$a") ;;
      "cur$b" ::= A "mbase" (V "$a") ;;
      "cur$e" ::= A "mend" (V "$a")) (
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      IF (BV.add 64 (V "size") 32 <=? V "x") (
        ("next" ::= V "cur" + V "size" ;;
         "next$b" ::= V "cur$b" ;;
         "next$e" ::= V "cur$e") ;;
        ("$a" ::= V "cur" + 0 ;;
         ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        ("$v" ::= BV.sub 64 (V "x") (V "size") ;;
         "$a" ::= V "next" + 0 ;;
         ASSERT (V "next$b" <=? V "next" + 0 &&? V "next" + 0 + 8 <=? V "next$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        ("$a" ::= V "cur" + 8 ;;
         ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
         "t" ::= A "mem" (V "$a") ;;
         "t$b" ::= A "mbase" (V "$a") ;;
         "t$e" ::= A "mend" (V "$a")) ;;
        ("$v" ::= V "t" ;;
         "$a" ::= V "next" + 8 ;;
         ASSERT (V "next$b" <=? V "next" + 8 &&? V "next" + 8 + 8 <=? V "next$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
         "mend"⟦V "$a"⟧ ::= V "t$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        "$v" ::= V "size" ;;
        "$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) (
        "$a" ::= V "cur" + 8 ;;
        ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
        "next" ::= A "mem" (V "$a") ;;
        "next$b" ::= A "mbase" (V "$a") ;;
        "next$e" ::= A "mend" (V "$a")) ;;
      IF (V "prv" !=? 0) (
        "$v" ::= V "next" ;;
        "$a" ::= V "prv" + 8 ;;
        ASSERT (V "prv$b" <=? V "prv" + 8 &&? V "prv" + 8 + 8 <=? V "prv$e") ;;
        "mbase"⟦V "$a"⟧ ::= V "next$b" ;;
        "mend"⟦V "$a"⟧ ::= V "next$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP) (
        "$v" ::= V "next" ;;
        "$a" ::= V "ctx" + 8 ;;
        ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
        "mbase"⟦V "$a"⟧ ::= V "next$b" ;;
        "mend"⟦V "$a"⟧ ::= V "next$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP) ;;
      ("t" ::= V "cur" + 16 ;;
       "t$b" ::= V "cur$b" ;;
       "t$e" ::= V "cur$e") ;;
      (G "ret_arena_get" ::= V "t" + 0 ;;
       G "ret_arena_get$b" ::= V "t$b" ;;
       G "ret_arena_get$e" ::= V "t$e") ;;
      RET)) ;;
  ("t" ::= 0 ;;
   "t$b" ::= 0 ;;
   "t$e" ::= 0) ;;
  (G "ret_arena_get" ::= V "t" + 0 ;;
   G "ret_arena_get$b" ::= V "t$b" ;;
   G "ret_arena_get$e" ::= V "t$e") ;;
  RET

def arena_putBody : Cmd :=
  ("cur" ::= V "p" + -16 ;;
   "cur$b" ::= V "p$b" ;;
   "cur$e" ::= V "p$e") ;;
  ("prv" ::= 0 ;;
   "prv$b" ::= 0 ;;
   "prv$e" ::= 0) ;;
  ("$a" ::= V "ctx" + 8 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
   "next" ::= A "mem" (V "$a") ;;
   "next$b" ::= A "mbase" (V "$a") ;;
   "next$e" ::= A "mend" (V "$a")) ;;
  WHILE (V "next" !=? 0 &&? V "next" <? V "cur") (
    ("prv" ::= V "next" + 0 ;;
     "prv$b" ::= V "next$b" ;;
     "prv$e" ::= V "next$e") ;;
    "$a" ::= V "next" + 8 ;;
    ASSERT (V "next$b" <=? V "next" + 8 &&? V "next" + 8 + 8 <=? V "next$e") ;;
    "next" ::= A "mem" (V "$a") ;;
    "next$b" ::= A "mbase" (V "$a") ;;
    "next$e" ::= A "mend" (V "$a")) ;;
  IF (V "prv" !=? 0) (
    "$v" ::= V "cur" ;;
    "$a" ::= V "prv" + 8 ;;
    ASSERT (V "prv$b" <=? V "prv" + 8 &&? V "prv" + 8 + 8 <=? V "prv$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
    "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) (
    "$v" ::= V "cur" ;;
    "$a" ::= V "ctx" + 8 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
    "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
  ("$v" ::= V "next" ;;
   "$a" ::= V "cur" + 8 ;;
   ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "next$b" ;;
   "mend"⟦V "$a"⟧ ::= V "next$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  WHEN (V "next" !=? 0) (
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "cur" + V "x" ==? V "next") (
      ("$a" ::= V "next" + 0 ;;
       ASSERT (V "next$b" <=? V "next" + 0 &&? V "next" + 0 + 8 <=? V "next$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$v" ::= BV.add 64 (V "x") (V "y") ;;
       "$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$a" ::= V "next" + 8 ;;
       ASSERT (V "next$b" <=? V "next" + 8 &&? V "next" + 8 + 8 <=? V "next$e") ;;
       "t" ::= A "mem" (V "$a") ;;
       "t$b" ::= A "mbase" (V "$a") ;;
       "t$e" ::= A "mend" (V "$a")) ;;
      "$v" ::= V "t" ;;
      "$a" ::= V "cur" + 8 ;;
      ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
      "mend"⟦V "$a"⟧ ::= V "t$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP)) ;;
  WHEN (V "prv" !=? 0) (
    ("$a" ::= V "prv" + 0 ;;
     ASSERT (V "prv$b" <=? V "prv" + 0 &&? V "prv" + 0 + 8 <=? V "prv$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "prv" + V "x" ==? V "cur") (
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$a" ::= V "prv" + 0 ;;
       ASSERT (V "prv$b" <=? V "prv" + 0 &&? V "prv" + 0 + 8 <=? V "prv$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$v" ::= BV.add 64 (V "x") (V "y") ;;
       "$a" ::= V "prv" + 0 ;;
       ASSERT (V "prv$b" <=? V "prv" + 0 &&? V "prv" + 0 + 8 <=? V "prv$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$a" ::= V "cur" + 8 ;;
       ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
       "t" ::= A "mem" (V "$a") ;;
       "t$b" ::= A "mbase" (V "$a") ;;
       "t$e" ::= A "mend" (V "$a")) ;;
      "$v" ::= V "t" ;;
      "$a" ::= V "prv" + 8 ;;
      ASSERT (V "prv$b" <=? V "prv" + 8 &&? V "prv" + 8 + 8 <=? V "prv$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
      "mend"⟦V "$a"⟧ ::= V "t$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP))

def arena_resizeBody : Cmd :=
  ("cur" ::= V "p" + -16 ;;
   "cur$b" ::= V "p$b" ;;
   "cur$e" ::= V "p$e") ;;
  ("$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 8 <=? V "ctx$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "size" ==? 0 ||? V "x" <=? V "size") (
    ("t" ::= 0 ;;
     "t$b" ::= 0 ;;
     "t$e" ::= 0) ;;
    (G "ret_arena_resize" ::= V "t" + 0 ;;
     G "ret_arena_resize$b" ::= V "t$b" ;;
     G "ret_arena_resize$e" ::= V "t$e") ;;
    RET) ;;
  CALL "ceil_to" [V "size", 16] ;;
  "size" ::= BV.add 64 (G "ret_ceil_to") 16 ;;
  ("$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "size" <=? V "x") (
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "fs" ::= BV.sub 64 (V "x") (V "size") ;;
    WHEN (V "fs" >=? 32) (
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("tmp" ::= V "cur" + (V "x" - V "fs") ;;
       "tmp$b" ::= V "cur$b" ;;
       "tmp$e" ::= V "cur$e") ;;
      ("$v" ::= V "fs" ;;
       "$a" ::= V "tmp" + 0 ;;
       ASSERT (V "tmp$b" <=? V "tmp" + 0 &&? V "tmp" + 0 + 8 <=? V "tmp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      CALL "arena_put" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "tmp" + 16, V "tmp$b", V "tmp$e"] ;;
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "$v" ::= BV.sub 64 (V "x") (V "fs") ;;
      "$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
    (G "ret_arena_resize" ::= V "p" + 0 ;;
     G "ret_arena_resize$b" ::= V "p$b" ;;
     G "ret_arena_resize$e" ::= V "p$e") ;;
    RET) ;;
  ("prv" ::= 0 ;;
   "prv$b" ::= 0 ;;
   "prv$e" ::= 0) ;;
  ("$a" ::= V "ctx" + 8 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
   "next" ::= A "mem" (V "$a") ;;
   "next$b" ::= A "mbase" (V "$a") ;;
   "next$e" ::= A "mend" (V "$a")) ;;
  WHILE (V "next" !=? 0 &&? V "next" <? V "cur") (
    ("prv" ::= V "next" + 0 ;;
     "prv$b" ::= V "next$b" ;;
     "prv$e" ::= V "next$e") ;;
    "$a" ::= V "next" + 8 ;;
    ASSERT (V "next$b" <=? V "next" + 8 &&? V "next" + 8 + 8 <=? V "next$e") ;;
    "next" ::= A "mem" (V "$a") ;;
    "next$b" ::= A "mbase" (V "$a") ;;
    "next$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "cur" + V "x" ==? V "next") (
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$a" ::= V "next" + 0 ;;
     ASSERT (V "next$b" <=? V "next" + 0 &&? V "next" + 0 + 8 <=? V "next$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "size" <=? BV.add 64 (V "x") (V "y")) (
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$a" ::= V "next" + 0 ;;
       ASSERT (V "next$b" <=? V "next" + 0 &&? V "next" + 0 + 8 <=? V "next$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "fs" ::= BV.sub 64 (BV.add 64 (V "x") (V "y")) (V "size") ;;
      IF (V "fs" >? 32) (
        ("tmp" ::= V "cur" + V "size" ;;
         "tmp$b" ::= V "cur$b" ;;
         "tmp$e" ::= V "cur$e") ;;
        IF (V "prv" !=? 0) (
          "$v" ::= V "tmp" ;;
          "$a" ::= V "prv" + 8 ;;
          ASSERT (V "prv$b" <=? V "prv" + 8 &&? V "prv" + 8 + 8 <=? V "prv$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "tmp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "tmp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) (
          "$v" ::= V "tmp" ;;
          "$a" ::= V "ctx" + 8 ;;
          ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "tmp$b" ;;
          "mend"⟦V "$a"⟧ ::= V "tmp$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
        ("$a" ::= V "next" + 8 ;;
         ASSERT (V "next$b" <=? V "next" + 8 &&? V "next" + 8 + 8 <=? V "next$e") ;;
         "t" ::= A "mem" (V "$a") ;;
         "t$b" ::= A "mbase" (V "$a") ;;
         "t$e" ::= A "mend" (V "$a")) ;;
        ("$v" ::= V "t" ;;
         "$a" ::= V "tmp" + 8 ;;
         ASSERT (V "tmp$b" <=? V "tmp" + 8 &&? V "tmp" + 8 + 8 <=? V "tmp$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
         "mend"⟦V "$a"⟧ ::= V "t$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        ("$v" ::= V "fs" ;;
         "$a" ::= V "tmp" + 0 ;;
         ASSERT (V "tmp$b" <=? V "tmp" + 0 &&? V "tmp" + 0 + 8 <=? V "tmp$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        "$v" ::= V "size" ;;
        "$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) (
        ("$a" ::= V "next" + 8 ;;
         ASSERT (V "next$b" <=? V "next" + 8 &&? V "next" + 8 + 8 <=? V "next$e") ;;
         "t" ::= A "mem" (V "$a") ;;
         "t$b" ::= A "mbase" (V "$a") ;;
         "t$e" ::= A "mend" (V "$a")) ;;
        IF (V "prv" !=? 0) (
          "$v" ::= V "t" ;;
          "$a" ::= V "prv" + 8 ;;
          ASSERT (V "prv$b" <=? V "prv" + 8 &&? V "prv" + 8 + 8 <=? V "prv$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
          "mend"⟦V "$a"⟧ ::= V "t$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) (
          "$v" ::= V "t" ;;
          "$a" ::= V "ctx" + 8 ;;
          ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
          "mend"⟦V "$a"⟧ ::= V "t$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
        ("$a" ::= V "next" + 0 ;;
         ASSERT (V "next$b" <=? V "next" + 0 &&? V "next" + 0 + 8 <=? V "next$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        ("$a" ::= V "cur" + 0 ;;
         ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "$v" ::= BV.add 64 (V "x") (V "y") ;;
        "$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
      (G "ret_arena_resize" ::= V "p" + 0 ;;
       G "ret_arena_resize$b" ::= V "p$b" ;;
       G "ret_arena_resize$e" ::= V "p$e") ;;
      RET)) ;;
  CALL "arena_get" [V "ctx" + 0, V "ctx$b", V "ctx$e", BV.sub 64 (V "size") 16] ;;
  ("np" ::= G "ret_arena_get" + 0 ;;
   "np$b" ::= G "ret_arena_get$b" ;;
   "np$e" ::= G "ret_arena_get$e") ;;
  WHEN (V "np" !=? 0) (
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "memcpy" [V "np" + 0, V "np$b", V "np$e", V "p" + 0, V "p$b", V "p$e", BV.sub 64 (V "x") 16] ;;
    CALL "arena_put" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e"]) ;;
  (G "ret_arena_resize" ::= V "np" + 0 ;;
   G "ret_arena_resize$b" ::= V "np$b" ;;
   G "ret_arena_resize$e" ::= V "np$e") ;;
  RET

def arena_initBody : Cmd :=
  WHEN (V "alc" ==? 0 ||? V "size" <? 64) (
    G "ret_arena_init" ::= 0 ;;
    RET) ;;
  CALL "ceil_to" [V "buf", 16] ;;
  "a" ::= G "ret_ceil_to" ;;
  ("ctx" ::= V "buf" + (V "a" - V "buf") ;;
   "ctx$b" ::= V "buf$b" ;;
   "ctx$e" ::= V "buf$e") ;;
  WHEN (V "ctx" ==? 0) (
    G "ret_arena_init" ::= 0 ;;
    RET) ;;
  "size" ::= BV.sub 64 (V "size") (V "ctx" - V "buf") ;;
  "size" ::= BV.band 64 (V "size") (BV.compl 64 15) ;;
  ("chunk" ::= V "ctx" + 16 ;;
   "chunk$b" ::= V "ctx$b" ;;
   "chunk$e" ::= V "ctx$e") ;;
  ("$v" ::= BV.sub 64 (V "size") 16 ;;
   "$a" ::= V "chunk" + 0 ;;
   ASSERT (V "chunk$b" <=? V "chunk" + 0 &&? V "chunk" + 0 + 8 <=? V "chunk$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("t" ::= 0 ;;
   "t$b" ::= 0 ;;
   "t$e" ::= 0) ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "chunk" + 8 ;;
   ASSERT (V "chunk$b" <=? V "chunk" + 8 &&? V "chunk" + 8 + 8 <=? V "chunk$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
   "mend"⟦V "$a"⟧ ::= V "t$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "size" ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 8 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "chunk" ;;
   "$a" ::= V "ctx" + 8 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "chunk$b" ;;
   "mend"⟦V "$a"⟧ ::= V "chunk$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= 4 ;;
   "$a" ::= V "alc" + 0 ;;
   ASSERT (V "alc$b" <=? V "alc" + 0 &&? V "alc" + 0 + 8 <=? V "alc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 5 ;;
   "$a" ::= V "alc" + 8 ;;
   ASSERT (V "alc$b" <=? V "alc" + 8 &&? V "alc" + 8 + 8 <=? V "alc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 6 ;;
   "$a" ::= V "alc" + 16 ;;
   ASSERT (V "alc$b" <=? V "alc" + 16 &&? V "alc" + 16 + 8 <=? V "alc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "ctx" ;;
   "$a" ::= V "alc" + 24 ;;
   ASSERT (V "alc$b" <=? V "alc" + 24 &&? V "alc" + 24 + 8 <=? V "alc$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "ctx$b" ;;
   "mend"⟦V "$a"⟧ ::= V "ctx$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  G "ret_arena_init" ::= 1 ;;
  RET

/-- The arena of the library code over a buffer from `malloc` driven by the
input: size `in[0] + (in[1] & 7) * 256`, the buffer starting `in[2] & 15`
bytes into a block 16 bytes larger. Then operations `op = in[i] & 3`: 0, 1
get `in[i+1] + ((in[i] >> 2) & 3) * 256` bytes; 2 put back slot
`(in[i] >> 2) & 7`; 3 resize slot `(in[i] >> 2) & 7` to
`in[i+1] + ((in[i] >> 5) & 3) * 256` bytes. A missing size byte ends the
operations; an empty slot makes a put or resize do nothing. Each block
obtained is filled over the size asked and kept in the first empty one of 8
slots (a stack array), or dropped when they are full; a failed resize keeps
the block it had. The calls go through the allocator record (a stack object)
the initialisation fills. Every pointer returned folds into a 32-bit hash
(`h * 31 + v`, `v` its offset from the block, 65535 for NULL). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_ceil_to" : GVar), ("ret_arena_init" : GVar), ("ret_arena_get" : GVar), ("ret_arena_get$b" : GVar), ("ret_arena_get$e" : GVar), ("ret_arena_resize" : GVar), ("ret_arena_resize$b" : GVar), ("ret_arena_resize$e" : GVar), ("h_kind" : GVar), ("h_b" : GVar), ("h_x" : GVar), ("h_size" : GVar), ("h_h" : GVar), ("h_ops" : GVar), ("h_i" : GVar), ("h_go" : GVar), ("h_op" : GVar), ("h_k" : GVar), ("h_sz" : GVar), ("h_fn" : GVar), ("h_mem" : GVar), ("h_mem$b" : GVar), ("h_mem$e" : GVar), ("h_alc" : GVar), ("h_alc$b" : GVar), ("h_alc$e" : GVar), ("h_slot" : GVar), ("h_slot$b" : GVar), ("h_slot$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("h_q" : GVar), ("h_q$b" : GVar), ("h_q$e" : GVar), ("h_cx" : GVar), ("h_cx$b" : GVar), ("h_cx$e" : GVar)]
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
    (("ceil_to", proc ["size", "unit"] ["$a", "$v"] ceil_toBody) : PName × Proc),
    (("arena_get", proc ["ctx", "ctx$b", "ctx$e", "size"] [("cur" : Var), ("cur$b" : Var), ("cur$e" : Var), ("prv" : Var), ("prv$b" : Var), ("prv$e" : Var), ("next" : Var), ("next$b" : Var), ("next$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("x" : Var), ("y" : Var), ("go" : Var), ("$a" : Var), ("$v" : Var)] arena_getBody) : PName × Proc),
    (("arena_put", proc ["ctx", "ctx$b", "ctx$e", "p", "p$b", "p$e"] ["cur", "cur$b", "cur$e", "prv", "prv$b", "prv$e", "next", "next$b", "next$e", "t", "t$b", "t$e", "x", "y", "$a", "$v"] arena_putBody) : PName × Proc),
    (("arena_resize", proc ["ctx", "ctx$b", "ctx$e", "p", "p$b", "p$e", "size"] [("cur" : Var), ("cur$b" : Var), ("cur$e" : Var), ("prv" : Var), ("prv$b" : Var), ("prv$e" : Var), ("next" : Var), ("next$b" : Var), ("next$e" : Var), ("tmp" : Var), ("tmp$b" : Var), ("tmp$e" : Var), ("np" : Var), ("np$b" : Var), ("np$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("x" : Var), ("y" : Var), ("fs" : Var), ("$a" : Var), ("$v" : Var)] arena_resizeBody) : PName × Proc),
    (("arena_init", proc ["alc", "alc$b", "alc$e", "buf", "buf$b", "buf$e", "size"] ["ctx", "ctx$b", "ctx$e", "chunk", "chunk$b", "chunk$e", "t", "t$b", "t$e", "a", "$a", "$v"] arena_initBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T839
