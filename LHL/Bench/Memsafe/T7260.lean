/-
  memsafe benchmark `memsafe_7260`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7260Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7260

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
  IF (G "$n" <? 3) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + 2 ;;
     ASSERT (G "$in$b" <=? G "$in" + 2 &&? G "$in" + 2 + 1 <=? G "$in$e") ;;
     "z" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "mk_ctx" [] ;;
    (G "h_c" ::= G "ret_mk_ctx" + 0 ;;
     G "h_c$b" ::= G "ret_mk_ctx$b" ;;
     G "h_c$e" ::= G "ret_mk_ctx$e") ;;
    CALL "mk_desc" [] ;;
    (G "h_d" ::= G "ret_mk_desc" + 0 ;;
     G "h_d$b" ::= G "ret_mk_desc$b" ;;
     G "h_d$e" ::= G "ret_mk_desc$e") ;;
    "k" ::= 1 + V "y" % 4 ;;
    CALL "calloc" [V "k", 32] ;;
    (G "h_ar" ::= G "ret_calloc" + 0 ;;
     G "h_ar$b" ::= G "ret_calloc$b" ;;
     G "h_ar$e" ::= G "ret_calloc$e") ;;
    IF (G "h_c" ==? 0 ||? G "h_d" ==? 0 ||? G "h_ar" ==? 0) (
      G "h_nomem" ::= 1) (
      "fl" ::= 0 ;;
      WHEN (BV.band 32 (V "x") 1 !=? 0) ("fl" ::= BV.bor 32 (V "fl") 4194304) ;;
      WHEN (BV.band 32 (V "x") 2 !=? 0) ("fl" ::= BV.bor 32 (V "fl") 2097152) ;;
      WHEN (BV.band 32 (V "x") 4 !=? 0) ("fl" ::= BV.bor 32 (V "fl") 1048576) ;;
      ("$v" ::= V "fl" ;;
       "$a" ::= G "h_c" + 304 ;;
       ASSERT (G "h_c$b" <=? G "h_c" + 304 &&? G "h_c" + 304 + 4 <=? G "h_c$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "m" ::= BV.band 32 (BV.lshr 32 (V "x") 4) 11 ;;
      WHEN (BV.band 32 (V "x") 8 !=? 0) ("m" ::= BV.bor 32 (V "m") 32768) ;;
      ("$v" ::= V "m" ;;
       "$a" ::= G "h_c" + 300 ;;
       ASSERT (G "h_c$b" <=? G "h_c" + 300 &&? G "h_c" + 300 + 4 <=? G "h_c$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "i" ::= 3 ;;
      "j" ::= 0 ;;
      WHILE (V "j" <? V "k" &&? V "i" <? G "$n" &&? G "h_nomem" ==? 0) (
        "t" ::= 0 ;;
        WHILE (V "t" <? 5 &&? V "i" <? G "$n") (
          ("$a" ::= G "$in" + V "i" ;;
           ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
           "m" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$v" ::= V "m" ;;
           "$a" ::= G "h_ar" + (32 * V "j" + V "t") ;;
           ASSERT (G "h_ar$b" <=? G "h_ar" + (32 * V "j" + V "t") &&? G "h_ar" + (32 * V "j" + V "t") + 1 <=? G "h_ar$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "i" ::= V "i" + 1 ;;
          "t" ::= V "t" + 1) ;;
        IF (V "i" <? G "$n") (
          "$a" ::= G "$in" + V "i" ;;
          ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
          "m" ::= A "mem" (V "$a") + 256 * 0) (
          "m" ::= 0) ;;
        ("$v" ::= V "m" ;;
         "$a" ::= G "h_ar" + (32 * V "j" + 24) ;;
         ASSERT (G "h_ar$b" <=? G "h_ar" + (32 * V "j" + 24) &&? G "h_ar" + (32 * V "j" + 24) + 1 <=? G "h_ar$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "i" ::= V "i" + 1 ;;
        IF (V "i" <? G "$n") (
          "$a" ::= G "$in" + V "i" ;;
          ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
          "m" ::= A "mem" (V "$a") + 256 * 0) (
          "m" ::= 0) ;;
        "sz" ::= V "m" % 9 ;;
        "i" ::= V "i" + 1 ;;
        WHEN (V "sz" !=? 0) (
          CALL "malloc" [V "sz"] ;;
          (G "h_q" ::= G "ret_malloc" + 0 ;;
           G "h_q$b" ::= G "ret_malloc$b" ;;
           G "h_q$e" ::= G "ret_malloc$e") ;;
          IF (G "h_q" ==? 0) (
            G "h_nomem" ::= 1) (
            "t" ::= 0 ;;
            WHILE (V "t" <? V "sz") (
              ("$a" ::= G "$in" + (V "i" + V "t") % G "$n" ;;
               ASSERT (G "$in$b" <=? G "$in" + (V "i" + V "t") % G "$n" &&? G "$in" + (V "i" + V "t") % G "$n" + 1 <=? G "$in$e") ;;
               "m" ::= A "mem" (V "$a") + 256 * 0) ;;
              ("$v" ::= V "m" ;;
               "$a" ::= G "h_q" + V "t" ;;
               ASSERT (G "h_q$b" <=? G "h_q" + V "t" &&? G "h_q" + V "t" + 1 <=? G "h_q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "t" ::= V "t" + 1) ;;
            "$v" ::= G "h_q" ;;
            "$a" ::= G "h_ar" + (32 * V "j" + 8) ;;
            ASSERT (G "h_ar$b" <=? G "h_ar" + (32 * V "j" + 8) &&? G "h_ar" + (32 * V "j" + 8) + 8 <=? G "h_ar$e") ;;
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
            SKIP)) ;;
        ("$v" ::= V "sz" ;;
         "$a" ::= G "h_ar" + (32 * V "j" + 16) ;;
         ASSERT (G "h_ar$b" <=? G "h_ar" + (32 * V "j" + 16) &&? G "h_ar" + (32 * V "j" + 16) + 8 <=? G "h_ar$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        "j" ::= V "j" + 1) ;;
      WHEN (G "h_nomem" ==? 0) (
        CALL "put_unk" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_ar" + 0, G "h_ar$b", G "h_ar$e", V "k"] ;;
        WHEN (G "g_jmp" ==? 0) (
          CALL "pos_set" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", V "z" % 6 - 1, BV.lshr 32 (V "z") 3]) ;;
        WHEN (G "g_jmp" ==? 0) (
          CALL "put_unk" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_ar" + 0, G "h_ar$b", G "h_ar$e", 1]) ;;
        WHEN (G "g_jmp" ==? 0) (
          (("$a" ::= G "h_d" + 264 ;;
            ASSERT (G "h_d$b" <=? G "h_d" + 264 &&? G "h_d" + 264 + 4 <=? G "h_d$e") ;;
            G "h_n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (G "h_n" >=? 2147483648) (G "h_n" ::= G "h_n" - 4294967296)) ;;
          ("$a" ::= G "h_d" + 252 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 252 &&? G "h_d" + 252 + 4 <=? G "h_d$e") ;;
           G "h_f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          CALL "malloc" [32 * G "h_n"] ;;
          (G "h_sv" ::= G "ret_malloc" + 0 ;;
           G "h_sv$b" ::= G "ret_malloc$b" ;;
           G "h_sv$e" ::= G "ret_malloc$e") ;;
          IF (G "h_sv" ==? 0) (
            G "h_nomem" ::= 1) (
            ("$a" ::= G "h_d" + 256 ;;
             ASSERT (G "h_d$b" <=? G "h_d" + 256 &&? G "h_d" + 256 + 8 <=? G "h_d$e") ;;
             G "h_q" ::= A "mem" (V "$a") ;;
             G "h_q$b" ::= A "mbase" (V "$a") ;;
             G "h_q$e" ::= A "mend" (V "$a")) ;;
            CALL "memcpy" [G "h_sv" + 0, G "h_sv$b", G "h_sv$e", G "h_q" + 0, G "h_q$b", G "h_q$e", 32 * G "h_n"] ;;
            CALL "ds_drop" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", 512, 0] ;;
            CALL "ds_drop" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", 65535, -1] ;;
            ("$a" ::= G "h_d" + 8 ;;
             ASSERT (G "h_d$b" <=? G "h_d" + 8 &&? G "h_d" + 8 + 4 <=? G "h_d$e") ;;
             G "h_v2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            "$a" ::= G "h_d" + 252 ;;
            ASSERT (G "h_d$b" <=? G "h_d" + 252 &&? G "h_d" + 252 + 4 <=? G "h_d$e") ;;
            G "h_f2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0))))))))

def pos_chkBody : Cmd :=
  "p" ::= BV.band 32 (V "p") 11 ;;
  ("$a" ::= V "c" + 300 ;;
   ASSERT (V "c$b" <=? V "c" + 300 &&? V "c" + 300 + 4 <=? V "c$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "p" ==? 0 &&? BV.band 32 (V "x") 32768 ==? 0) (
    CALL "app_soft" [V "c" + 0, V "c$b", V "c$e"] ;;
    WHEN (G "g_jmp" ==? 1) RET ;;
    ("$a" ::= V "c" + 300 ;;
     ASSERT (V "c$b" <=? V "c" + 300 &&? V "c" + 300 + 4 <=? V "c$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "p" ::= BV.band 32 (V "x") 11) ;;
  WHEN (V "p" ==? 0) (
    CALL "fail" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  WHILE (V "p" !=? BV.band 32 (V "p") (BV.sub 32 0 (V "p"))) (
    "p" ::= BV.band 32 (V "p") (BV.xor 32 (BV.band 32 (V "p") (BV.sub 32 0 (V "p"))) 4294967295)) ;;
  G "ret_pos_chk" ::= V "p" ;;
  RET

def put_unkBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "d" ==? 0 ||? V "k" <=? 0 ||? V "src" ==? 0) RET ;;
  ("$a" ::= V "d" + 256 ;;
   ASSERT (V "d$b" <=? V "d" + 256 &&? V "d" + 256 + 8 <=? V "d$e") ;;
   "prv" ::= A "mem" (V "$a") ;;
   "prv$b" ::= A "mbase" (V "$a") ;;
   "prv$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "d" + 264 ;;
    ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
  CALL "m_rearr" [V "c" + 0, V "c$b", V "c$e", V "prv" + 0, V "prv$b", V "prv$e", V "n", V "k", 32] ;;
  WHEN (G "g_jmp" ==? 1) RET ;;
  ("np" ::= G "ret_m_rearr" + 0 ;;
   "np$b" ::= G "ret_m_rearr$b" ;;
   "np$e" ::= G "ret_m_rearr$e") ;;
  WHEN (V "np" ==? 0) (
    CALL "ck_report" [V "c" + 0, V "c$b", V "c$e", 1] ;;
    RET) ;;
  ("$a" ::= V "d" + 256 ;;
   ASSERT (V "d$b" <=? V "d" + 256 &&? V "d" + 256 + 8 <=? V "d$e") ;;
   "prv" ::= A "mem" (V "$a") ;;
   "prv$b" ::= A "mbase" (V "$a") ;;
   "prv$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "np" ;;
   "$a" ::= V "d" + 256 ;;
   ASSERT (V "d$b" <=? V "d" + 256 &&? V "d" + 256 + 8 <=? V "d$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "np$b" ;;
   "mend"⟦V "$a"⟧ ::= V "np$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "d" + 252 ;;
   ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= BV.bor 32 (V "x") 512 ;;
   "$a" ::= V "d" + 252 ;;
   ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (("$a" ::= V "d" + 264 ;;
    ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
  ("np" ::= V "np" + 32 * V "n" ;;
   "np$b" ::= V "np$b" ;;
   "np$e" ::= V "np$e") ;;
  WHILE (V "k" >? 0) (
    CALL "memcpy" [V "np" + 0, V "np$b", V "np$e", V "src" + 0, V "src$b", V "src$e", 5] ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "np" + 4 ;;
     ASSERT (V "np$b" <=? V "np" + 4 &&? V "np" + 4 + 1 <=? V "np$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$a" ::= V "src" + 24 ;;
     ASSERT (V "src$b" <=? V "src" + 24 &&? V "src" + 24 + 1 <=? V "src$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "pos_chk" [V "c" + 0, V "c$b", V "c$e", V "x"] ;;
    WHEN (G "g_jmp" ==? 1) RET ;;
    ("$v" ::= G "ret_pos_chk" ;;
     "$a" ::= V "np" + 24 ;;
     ASSERT (V "np$b" <=? V "np" + 24 &&? V "np" + 24 + 1 <=? V "np$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$a" ::= V "src" + 16 ;;
     ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
     "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    IF (V "sz" ==? 0) (
      ("q" ::= 0 ;;
       "q$b" ::= 0 ;;
       "q$e" ::= 0) ;;
      ("$v" ::= V "q" ;;
       "$a" ::= V "np" + 8 ;;
       ASSERT (V "np$b" <=? V "np" + 8 &&? V "np" + 8 + 8 <=? V "np$e") ;;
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
      ("$v" ::= 0 ;;
       "$a" ::= V "np" + 16 ;;
       ASSERT (V "np$b" <=? V "np" + 16 &&? V "np" + 16 + 8 <=? V "np$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("np" ::= V "np" + 32 ;;
       "np$b" ::= V "np$b" ;;
       "np$e" ::= V "np$e") ;;
      (("$a" ::= V "d" + 264 ;;
        ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
        "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
      "$v" ::= V "n" + 1 ;;
      "$a" ::= V "d" + 264 ;;
      ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) (
      CALL "m_base" [V "c" + 0, V "c$b", V "c$e", V "sz"] ;;
      ("q" ::= G "ret_m_base" + 0 ;;
       "q$b" ::= G "ret_m_base$b" ;;
       "q$e" ::= G "ret_m_base$e") ;;
      ("$v" ::= V "q" ;;
       "$a" ::= V "np" + 8 ;;
       ASSERT (V "np$b" <=? V "np" + 8 &&? V "np" + 8 + 8 <=? V "np$e") ;;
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
      IF (V "q" ==? 0) (
        CALL "ck_report" [V "c" + 0, V "c$b", V "c$e", 1] ;;
        WHEN (G "g_jmp" ==? 1) RET) (
        ("$a" ::= V "src" + 8 ;;
         ASSERT (V "src$b" <=? V "src" + 8 &&? V "src" + 8 + 8 <=? V "src$e") ;;
         "sd" ::= A "mem" (V "$a") ;;
         "sd$b" ::= A "mbase" (V "$a") ;;
         "sd$e" ::= A "mend" (V "$a")) ;;
        CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "sd" + 0, V "sd$b", V "sd$e", V "sz"] ;;
        ("$v" ::= V "sz" ;;
         "$a" ::= V "np" + 16 ;;
         ASSERT (V "np$b" <=? V "np" + 16 &&? V "np" + 16 + 8 <=? V "np$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        ("np" ::= V "np" + 32 ;;
         "np$b" ::= V "np$b" ;;
         "np$e" ::= V "np$e") ;;
        (("$a" ::= V "d" + 264 ;;
          ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
          "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
        "$v" ::= V "n" + 1 ;;
        "$a" ::= V "d" + 264 ;;
        ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP)) ;;
    "k" ::= V "k" - 1 ;;
    "src" ::= V "src" + 32 ;;
    "src$b" ::= V "src$b" ;;
    "src$e" ::= V "src$e") ;;
  CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "prv" + 0, V "prv$b", V "prv$e"]

def pos_setBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "d" ==? 0) RET ;;
  (("$a" ::= V "d" + 264 ;;
    ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
  WHEN (V "i" >=? 0 &&? V "i" <? V "n") (
    WHEN (BV.band 32 (V "p") 11 ==? 0) (
      CALL "app_err" [V "c" + 0, V "c$b", V "c$e"] ;;
      WHEN (G "g_jmp" ==? 1) RET ;;
      IF (BV.band 32 (V "p") 4 !=? 0) ("p" ::= 8) ("p" ::= 1)) ;;
    CALL "pos_chk" [V "c" + 0, V "c$b", V "c$e", V "p"] ;;
    WHEN (G "g_jmp" ==? 1) RET ;;
    ("$a" ::= V "d" + 256 ;;
     ASSERT (V "d$b" <=? V "d" + 256 &&? V "d" + 256 + 8 <=? V "d$e") ;;
     "t" ::= A "mem" (V "$a") ;;
     "t$b" ::= A "mbase" (V "$a") ;;
     "t$e" ::= A "mend" (V "$a")) ;;
    "$v" ::= G "ret_pos_chk" ;;
    "$a" ::= V "t" + (32 * V "i" + 24) ;;
    ASSERT (V "t$b" <=? V "t" + (32 * V "i" + 24) &&? V "t" + (32 * V "i" + 24) + 1 <=? V "t$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP)

def m_baseBody : Cmd :=
  WHEN (V "c" !=? 0) (
    ("$a" ::= V "c" + 1064 ;;
     ASSERT (V "c$b" <=? V "c" + 1064 &&? V "c" + 1064 + 8 <=? V "c$e") ;;
     "f" ::= A "mem" (V "$a") ;;
     "f$b" ::= A "mbase" (V "$a") ;;
     "f$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "f" !=? 0) FAIL) ;;
  CALL "malloc" [V "n"] ;;
  ("f" ::= G "ret_malloc" + 0 ;;
   "f$b" ::= G "ret_malloc$b" ;;
   "f$e" ::= G "ret_malloc$e") ;;
  (G "ret_m_base" ::= V "f" + 0 ;;
   G "ret_m_base$b" ::= V "f$b" ;;
   G "ret_m_base$e" ::= V "f$e") ;;
  RET

def m_freeBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "p" ==? 0) RET ;;
  ("$a" ::= V "c" + 1072 ;;
   ASSERT (V "c$b" <=? V "c" + 1072 &&? V "c" + 1072 + 8 <=? V "c$e") ;;
   "f" ::= A "mem" (V "$a") ;;
   "f$b" ::= A "mbase" (V "$a") ;;
   "f$e" ::= A "mend" (V "$a")) ;;
  IF (V "f" !=? 0) FAIL (CALL "free" [V "p" + 0, V "p$b", V "p$e"])

def m_arr_chkBody : Cmd :=
  IF (V "k" <=? 18446744073709551615 / V "es") (
    CALL "m_base" [V "c" + 0, V "c$b", V "c$e", BV.mul 64 (V "k") (V "es")] ;;
    ("r" ::= G "ret_m_base" + 0 ;;
     "r$b" ::= G "ret_m_base$b" ;;
     "r$e" ::= G "ret_m_base$e") ;;
    (G "ret_m_arr_chk" ::= V "r" + 0 ;;
     G "ret_m_arr_chk$b" ::= V "r$b" ;;
     G "ret_m_arr_chk$e" ::= V "r$e") ;;
    RET) (
    G "ret_m_arr_chk" ::= 0 ;;
    G "ret_m_arr_chk$b" ::= 0 ;;
    G "ret_m_arr_chk$e" ::= 0)

def m_rearrBody : Cmd :=
  WHEN (V "ka" <=? 0 ||? V "es" ==? 0 ||? V "ko" <? 0 ||? V "prv" ==? 0 &&? V "ko" >? 0) (
    CALL "fail" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  WHEN (V "ka" <=? 2147483647 - V "ko") (
    CALL "m_arr_chk" [V "c" + 0, V "c$b", V "c$e", V "ko" + V "ka", V "es"] ;;
    ("nw" ::= G "ret_m_arr_chk" + 0 ;;
     "nw$b" ::= G "ret_m_arr_chk$b" ;;
     "nw$e" ::= G "ret_m_arr_chk$e") ;;
    WHEN (V "nw" !=? 0) (
      WHEN (V "ko" >? 0) (
        CALL "memcpy" [V "nw" + 0, V "nw$b", V "nw$e", V "prv" + 0, V "prv$b", V "prv$e", BV.mul 64 (V "es") (V "ko")]) ;;
      ("q" ::= V "nw" + BV.mul 64 (V "es") (V "ko") ;;
       "q$b" ::= V "nw$b" ;;
       "q$e" ::= V "nw$e") ;;
      CALL "memset" [V "q" + 0, V "q$b", V "q$e", 0, BV.mul 64 (V "es") (V "ka")] ;;
      (G "ret_m_rearr" ::= V "nw" + 0 ;;
       G "ret_m_rearr$b" ::= V "nw$b" ;;
       G "ret_m_rearr$e" ::= V "nw$e") ;;
      RET)) ;;
  G "ret_m_rearr" ::= 0 ;;
  G "ret_m_rearr$b" ::= 0 ;;
  G "ret_m_rearr$e" ::= 0

def app_softBody : Cmd :=
  ("$a" ::= V "c" + 304 ;;
   ASSERT (V "c$b" <=? V "c" + 304 &&? V "c" + 304 + 4 <=? V "c$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "x") 2097152 !=? 0) (
    CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0]) (
    CALL "fail" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0])

def app_errBody : Cmd :=
  ("$a" ::= V "c" + 304 ;;
   ASSERT (V "c$b" <=? V "c" + 304 &&? V "c" + 304 + 4 <=? V "c$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "x") 4194304 !=? 0) (
    CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0]) (
    CALL "fail" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0])

def ck_mildBody : Cmd :=
  CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0]

def ck_errBody : Cmd :=
  CALL "fail" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0]

def ck_softBody : Cmd :=
  ("$a" ::= V "c" + 304 ;;
   ASSERT (V "c$b" <=? V "c" + 304 &&? V "c" + 304 + 4 <=? V "c$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "x") 1048576 !=? 0) (
    CALL "ck_mild" [V "c" + 0, V "c$b", V "c$e"]) (
    CALL "ck_err" [V "c" + 0, V "c$b", V "c$e"])

def ck_reportBody : Cmd :=
  ("$a" ::= V "c" + 300 ;;
   ASSERT (V "c$b" <=? V "c" + 300 &&? V "c" + 300 + 4 <=? V "c$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "x") 32768 !=? 0) (
    IF (V "lvl" <? 2) (
      CALL "ck_mild" [V "c" + 0, V "c$b", V "c$e"]) (
      CALL "ck_soft" [V "c" + 0, V "c$b", V "c$e"])) (
    IF (V "lvl" <? 1) (
      CALL "app_soft" [V "c" + 0, V "c$b", V "c$e"]) (
      CALL "app_err" [V "c" + 0, V "c$b", V "c$e"]))

def ds_dropBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "d" ==? 0) RET ;;
  ("$a" ::= V "d" + 120 ;;
   ASSERT (V "d$b" <=? V "d" + 120 &&? V "d" + 120 + 8 <=? V "d$e") ;;
   "t" ::= A "mem" (V "$a") ;;
   "t$b" ::= A "mbase" (V "$a") ;;
   "t$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 16384) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "t" !=? 0 &&? V "own" ==? 1) (
    IF (V "k" !=? -1) (
      ("e" ::= V "t" + 56 * V "k" ;;
       "e$b" ::= V "t$b" ;;
       "e$e" ::= V "t$e") ;;
      ("$a" ::= V "e" + 8 ;;
       ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
       "q" ::= A "mem" (V "$a") ;;
       "q$b" ::= A "mbase" (V "$a") ;;
       "q$e" ::= A "mend" (V "$a")) ;;
      CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
      ("q" ::= 0 ;;
       "q$b" ::= 0 ;;
       "q$e" ::= 0) ;;
      "$v" ::= V "q" ;;
      "$a" ::= V "e" + 8 ;;
      ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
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
      SKIP) (
      "i" ::= 0 ;;
      (("$a" ::= V "d" + 108 ;;
        ASSERT (V "d$b" <=? V "d" + 108 &&? V "d" + 108 + 4 <=? V "d$e") ;;
        "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
      WHILE (V "i" <? V "n") (
        ("$a" ::= V "d" + 120 ;;
         ASSERT (V "d$b" <=? V "d" + 120 &&? V "d" + 120 + 8 <=? V "d$e") ;;
         "t" ::= A "mem" (V "$a") ;;
         "t$b" ::= A "mbase" (V "$a") ;;
         "t$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "t" + (56 * V "i" + 8) ;;
         ASSERT (V "t$b" <=? V "t" + (56 * V "i" + 8) &&? V "t" + (56 * V "i" + 8) + 8 <=? V "t$e") ;;
         "q" ::= A "mem" (V "$a") ;;
         "q$b" ::= A "mbase" (V "$a") ;;
         "q$e" ::= A "mend" (V "$a")) ;;
        CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
        "i" ::= V "i" + 1 ;;
        ("$a" ::= V "d" + 108 ;;
         ASSERT (V "d$b" <=? V "d" + 108 &&? V "d" + 108 + 4 <=? V "d$e") ;;
         "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
      (("$a" ::= V "d" + 120 ;;
        ASSERT (V "d$b" <=? V "d" + 120 &&? V "d" + 120 + 8 <=? V "d$e") ;;
        "q" ::= A "mem" (V "$a") ;;
        "q$b" ::= A "mbase" (V "$a") ;;
        "q$e" ::= A "mend" (V "$a")) ;;
       CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
       ("q" ::= 0 ;;
        "q$b" ::= 0 ;;
        "q$e" ::= 0) ;;
       "$v" ::= V "q" ;;
       "$a" ::= V "d" + 120 ;;
       ASSERT (V "d$b" <=? V "d" + 120 &&? V "d" + 120 + 8 <=? V "d$e") ;;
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
      ("$v" ::= 0 ;;
       "$a" ::= V "d" + 108 ;;
       ASSERT (V "d$b" <=? V "d" + 108 &&? V "d" + 108 + 4 <=? V "d$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "$v" ::= 0 ;;
      "$a" ::= V "d" + 112 ;;
      ASSERT (V "d$b" <=? V "d" + 112 &&? V "d" + 112 + 4 <=? V "d$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP)) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 8192) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "own" ==? 1) (
    (("$a" ::= V "d" + 8 ;;
      ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "$v" ::= BV.band 32 (V "x") 4294967279 ;;
     "$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    (("$a" ::= V "d" + 144 ;;
      ASSERT (V "d$b" <=? V "d" + 144 &&? V "d" + 144 + 8 <=? V "d$e") ;;
      "q" ::= A "mem" (V "$a") ;;
      "q$b" ::= A "mbase" (V "$a") ;;
      "q$e" ::= A "mend" (V "$a")) ;;
     CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
     ("q" ::= 0 ;;
      "q$b" ::= 0 ;;
      "q$e" ::= 0) ;;
     "$v" ::= V "q" ;;
     "$a" ::= V "d" + 144 ;;
     ASSERT (V "d$b" <=? V "d" + 144 &&? V "d" + 144 + 8 <=? V "d$e") ;;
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
    "$v" ::= 0 ;;
    "$a" ::= V "d" + 34 ;;
    ASSERT (V "d$b" <=? V "d" + 34 &&? V "d" + 34 + 2 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 256) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "own" ==? 1) (
    ("$a" ::= V "d" + 288 ;;
     ASSERT (V "d$b" <=? V "d" + 288 &&? V "d" + 288 + 8 <=? V "d$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
    ("$a" ::= V "d" + 296 ;;
     ASSERT (V "d$b" <=? V "d" + 296 &&? V "d" + 296 + 8 <=? V "d$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
    ("q" ::= 0 ;;
     "q$b" ::= 0 ;;
     "q$e" ::= 0) ;;
    ("$v" ::= V "q" ;;
     "$a" ::= V "d" + 288 ;;
     ASSERT (V "d$b" <=? V "d" + 288 &&? V "d" + 288 + 8 <=? V "d$e") ;;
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
    ("$v" ::= V "q" ;;
     "$a" ::= V "d" + 296 ;;
     ASSERT (V "d$b" <=? V "d" + 296 &&? V "d" + 296 + 8 <=? V "d$e") ;;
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
    ("$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= BV.band 32 (V "x") 4294950911 ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 128) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "own" ==? 1) (
    ("$a" ::= V "d" + 216 ;;
     ASSERT (V "d$b" <=? V "d" + 216 &&? V "d" + 216 + 8 <=? V "d$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
    ("$a" ::= V "d" + 232 ;;
     ASSERT (V "d$b" <=? V "d" + 232 &&? V "d" + 232 + 8 <=? V "d$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
    ("q" ::= 0 ;;
     "q$b" ::= 0 ;;
     "q$e" ::= 0) ;;
    ("$v" ::= V "q" ;;
     "$a" ::= V "d" + 216 ;;
     ASSERT (V "d$b" <=? V "d" + 216 &&? V "d" + 216 + 8 <=? V "d$e") ;;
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
    ("$v" ::= V "q" ;;
     "$a" ::= V "d" + 232 ;;
     ASSERT (V "d$b" <=? V "d" + 232 &&? V "d" + 232 + 8 <=? V "d$e") ;;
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
    ("$a" ::= V "d" + 240 ;;
     ASSERT (V "d$b" <=? V "d" + 240 &&? V "d" + 240 + 8 <=? V "d$e") ;;
     "t" ::= A "mem" (V "$a") ;;
     "t$b" ::= A "mbase" (V "$a") ;;
     "t$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "t" !=? 0) (
      "i" ::= 0 ;;
      ("$a" ::= V "d" + 249 ;;
       ASSERT (V "d$b" <=? V "d" + 249 &&? V "d" + 249 + 1 <=? V "d$e") ;;
       "n" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHILE (V "i" <? V "n") (
        ("$a" ::= V "d" + 240 ;;
         ASSERT (V "d$b" <=? V "d" + 240 &&? V "d" + 240 + 8 <=? V "d$e") ;;
         "t" ::= A "mem" (V "$a") ;;
         "t$b" ::= A "mbase" (V "$a") ;;
         "t$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "t" + 8 * V "i" ;;
         ASSERT (V "t$b" <=? V "t" + 8 * V "i" &&? V "t" + 8 * V "i" + 8 <=? V "t$e") ;;
         "q" ::= A "mem" (V "$a") ;;
         "q$b" ::= A "mbase" (V "$a") ;;
         "q$e" ::= A "mend" (V "$a")) ;;
        CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
        "i" ::= V "i" + 1 ;;
        "$a" ::= V "d" + 249 ;;
        ASSERT (V "d$b" <=? V "d" + 249 &&? V "d" + 249 + 1 <=? V "d$e") ;;
        "n" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= V "d" + 240 ;;
       ASSERT (V "d$b" <=? V "d" + 240 &&? V "d" + 240 + 8 <=? V "d$e") ;;
       "q" ::= A "mem" (V "$a") ;;
       "q$b" ::= A "mbase" (V "$a") ;;
       "q$e" ::= A "mend" (V "$a")) ;;
      CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
      ("q" ::= 0 ;;
       "q$b" ::= 0 ;;
       "q$e" ::= 0) ;;
      "$v" ::= V "q" ;;
      "$a" ::= V "d" + 240 ;;
      ASSERT (V "d$b" <=? V "d" + 240 &&? V "d" + 240 + 8 <=? V "d$e") ;;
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
    ("$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= BV.band 32 (V "x") 4294966271 ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 16) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "own" ==? 1) (
    ("$a" ::= V "d" + 56 ;;
     ASSERT (V "d$b" <=? V "d" + 56 &&? V "d" + 56 + 8 <=? V "d$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
    ("$a" ::= V "d" + 64 ;;
     ASSERT (V "d$b" <=? V "d" + 64 &&? V "d" + 64 + 8 <=? V "d$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
    ("q" ::= 0 ;;
     "q$b" ::= 0 ;;
     "q$e" ::= 0) ;;
    ("$v" ::= V "q" ;;
     "$a" ::= V "d" + 56 ;;
     ASSERT (V "d$b" <=? V "d" + 56 &&? V "d" + 56 + 8 <=? V "d$e") ;;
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
    ("$v" ::= V "q" ;;
     "$a" ::= V "d" + 64 ;;
     ASSERT (V "d$b" <=? V "d" + 64 &&? V "d" + 64 + 8 <=? V "d$e") ;;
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
    ("$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= BV.band 32 (V "x") 4294963199 ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  ("$a" ::= V "d" + 272 ;;
   ASSERT (V "d$b" <=? V "d" + 272 &&? V "d" + 272 + 8 <=? V "d$e") ;;
   "t" ::= A "mem" (V "$a") ;;
   "t$b" ::= A "mbase" (V "$a") ;;
   "t$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 32) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "t" !=? 0 &&? V "own" ==? 1) (
    IF (V "k" !=? -1) (
      ("e" ::= V "t" + 32 * V "k" ;;
       "e$b" ::= V "t$b" ;;
       "e$e" ::= V "t$e") ;;
      ("$a" ::= V "e" + 0 ;;
       ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
       "q" ::= A "mem" (V "$a") ;;
       "q$b" ::= A "mbase" (V "$a") ;;
       "q$e" ::= A "mend" (V "$a")) ;;
      CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
      ("$a" ::= V "e" + 16 ;;
       ASSERT (V "e$b" <=? V "e" + 16 &&? V "e" + 16 + 8 <=? V "e$e") ;;
       "q" ::= A "mem" (V "$a") ;;
       "q$b" ::= A "mbase" (V "$a") ;;
       "q$e" ::= A "mend" (V "$a")) ;;
      CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
      ("q" ::= 0 ;;
       "q$b" ::= 0 ;;
       "q$e" ::= 0) ;;
      ("$v" ::= V "q" ;;
       "$a" ::= V "e" + 0 ;;
       ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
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
      "$v" ::= V "q" ;;
      "$a" ::= V "e" + 16 ;;
      ASSERT (V "e$b" <=? V "e" + 16 &&? V "e" + 16 + 8 <=? V "e$e") ;;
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
      SKIP) (
      "i" ::= 0 ;;
      (("$a" ::= V "d" + 280 ;;
        ASSERT (V "d$b" <=? V "d" + 280 &&? V "d" + 280 + 4 <=? V "d$e") ;;
        "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
      WHILE (V "i" <? V "n") (
        ("$a" ::= V "d" + 272 ;;
         ASSERT (V "d$b" <=? V "d" + 272 &&? V "d" + 272 + 8 <=? V "d$e") ;;
         "t" ::= A "mem" (V "$a") ;;
         "t$b" ::= A "mbase" (V "$a") ;;
         "t$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "t" + 32 * V "i" ;;
         ASSERT (V "t$b" <=? V "t" + 32 * V "i" &&? V "t" + 32 * V "i" + 8 <=? V "t$e") ;;
         "q" ::= A "mem" (V "$a") ;;
         "q$b" ::= A "mbase" (V "$a") ;;
         "q$e" ::= A "mend" (V "$a")) ;;
        CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
        ("$a" ::= V "t" + (32 * V "i" + 16) ;;
         ASSERT (V "t$b" <=? V "t" + (32 * V "i" + 16) &&? V "t" + (32 * V "i" + 16) + 8 <=? V "t$e") ;;
         "q" ::= A "mem" (V "$a") ;;
         "q$b" ::= A "mbase" (V "$a") ;;
         "q$e" ::= A "mend" (V "$a")) ;;
        CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
        "i" ::= V "i" + 1 ;;
        ("$a" ::= V "d" + 280 ;;
         ASSERT (V "d$b" <=? V "d" + 280 &&? V "d" + 280 + 4 <=? V "d$e") ;;
         "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
      (("$a" ::= V "d" + 272 ;;
        ASSERT (V "d$b" <=? V "d" + 272 &&? V "d" + 272 + 8 <=? V "d$e") ;;
        "q" ::= A "mem" (V "$a") ;;
        "q$b" ::= A "mbase" (V "$a") ;;
        "q$e" ::= A "mend" (V "$a")) ;;
       CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
       ("q" ::= 0 ;;
        "q$b" ::= 0 ;;
        "q$e" ::= 0) ;;
       "$v" ::= V "q" ;;
       "$a" ::= V "d" + 272 ;;
       ASSERT (V "d$b" <=? V "d" + 272 &&? V "d" + 272 + 8 <=? V "d$e") ;;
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
      ("$v" ::= 0 ;;
       "$a" ::= V "d" + 280 ;;
       ASSERT (V "d$b" <=? V "d" + 280 &&? V "d" + 280 + 4 <=? V "d$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$a" ::= V "d" + 8 ;;
       ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "$v" ::= BV.band 32 (V "x") 4294959103 ;;
      "$a" ::= V "d" + 8 ;;
      ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP)) ;;
  ("$a" ::= V "d" + 256 ;;
   ASSERT (V "d$b" <=? V "d" + 256 &&? V "d" + 256 + 8 <=? V "d$e") ;;
   "t" ::= A "mem" (V "$a") ;;
   "t$b" ::= A "mbase" (V "$a") ;;
   "t$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 512) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "t" !=? 0 &&? V "own" ==? 1) (
    IF (V "k" !=? -1) (
      ("e" ::= V "t" + 32 * V "k" ;;
       "e$b" ::= V "t$b" ;;
       "e$e" ::= V "t$e") ;;
      ("$a" ::= V "e" + 8 ;;
       ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
       "q" ::= A "mem" (V "$a") ;;
       "q$b" ::= A "mbase" (V "$a") ;;
       "q$e" ::= A "mend" (V "$a")) ;;
      CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
      ("q" ::= 0 ;;
       "q$b" ::= 0 ;;
       "q$e" ::= 0) ;;
      "$v" ::= V "q" ;;
      "$a" ::= V "e" + 8 ;;
      ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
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
      SKIP) (
      "i" ::= 0 ;;
      (("$a" ::= V "d" + 264 ;;
        ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
        "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
      WHILE (V "i" <? V "n") (
        ("$a" ::= V "d" + 256 ;;
         ASSERT (V "d$b" <=? V "d" + 256 &&? V "d" + 256 + 8 <=? V "d$e") ;;
         "t" ::= A "mem" (V "$a") ;;
         "t$b" ::= A "mbase" (V "$a") ;;
         "t$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "t" + (32 * V "i" + 8) ;;
         ASSERT (V "t$b" <=? V "t" + (32 * V "i" + 8) &&? V "t" + (32 * V "i" + 8) + 8 <=? V "t$e") ;;
         "q" ::= A "mem" (V "$a") ;;
         "q$b" ::= A "mbase" (V "$a") ;;
         "q$e" ::= A "mend" (V "$a")) ;;
        CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
        "i" ::= V "i" + 1 ;;
        ("$a" ::= V "d" + 264 ;;
         ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
         "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
      (("$a" ::= V "d" + 256 ;;
        ASSERT (V "d$b" <=? V "d" + 256 &&? V "d" + 256 + 8 <=? V "d$e") ;;
        "q" ::= A "mem" (V "$a") ;;
        "q$b" ::= A "mbase" (V "$a") ;;
        "q$e" ::= A "mend" (V "$a")) ;;
       CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
       ("q" ::= 0 ;;
        "q$b" ::= 0 ;;
        "q$e" ::= 0) ;;
       "$v" ::= V "q" ;;
       "$a" ::= V "d" + 256 ;;
       ASSERT (V "d$b" <=? V "d" + 256 &&? V "d" + 256 + 8 <=? V "d$e") ;;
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
      "$v" ::= 0 ;;
      "$a" ::= V "d" + 264 ;;
      ASSERT (V "d$b" <=? V "d" + 264 &&? V "d" + 264 + 4 <=? V "d$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP)) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 32768) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "own" ==? 1) (
    ("$a" ::= V "d" + 200 ;;
     ASSERT (V "d$b" <=? V "d" + 200 &&? V "d" + 200 + 8 <=? V "d$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "q" !=? 0) (
      ("$a" ::= V "d" + 200 ;;
       ASSERT (V "d$b" <=? V "d" + 200 &&? V "d" + 200 + 8 <=? V "d$e") ;;
       "q" ::= A "mem" (V "$a") ;;
       "q$b" ::= A "mbase" (V "$a") ;;
       "q$e" ::= A "mend" (V "$a")) ;;
      CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
      ("q" ::= 0 ;;
       "q$b" ::= 0 ;;
       "q$e" ::= 0) ;;
      "$v" ::= V "q" ;;
      "$a" ::= V "d" + 200 ;;
      ASSERT (V "d$b" <=? V "d" + 200 &&? V "d" + 200 + 8 <=? V "d$e") ;;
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
    ("$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= BV.band 32 (V "x") 4294901759 ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 8) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "own" ==? 1) (
    (("$a" ::= V "d" + 208 ;;
      ASSERT (V "d$b" <=? V "d" + 208 &&? V "d" + 208 + 8 <=? V "d$e") ;;
      "q" ::= A "mem" (V "$a") ;;
      "q$b" ::= A "mbase" (V "$a") ;;
      "q$e" ::= A "mend" (V "$a")) ;;
     CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
     ("q" ::= 0 ;;
      "q$b" ::= 0 ;;
      "q$e" ::= 0) ;;
     "$v" ::= V "q" ;;
     "$a" ::= V "d" + 208 ;;
     ASSERT (V "d$b" <=? V "d" + 208 &&? V "d" + 208 + 8 <=? V "d$e") ;;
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
    ("$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= BV.band 32 (V "x") 4294967231 ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 4096) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "own" ==? 1) (
    (("$a" ::= V "d" + 24 ;;
      ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 8 <=? V "d$e") ;;
      "q" ::= A "mem" (V "$a") ;;
      "q$b" ::= A "mbase" (V "$a") ;;
      "q$e" ::= A "mend" (V "$a")) ;;
     CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
     ("q" ::= 0 ;;
      "q$b" ::= 0 ;;
      "q$e" ::= 0) ;;
     "$v" ::= V "q" ;;
     "$a" ::= V "d" + 24 ;;
     ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 8 <=? V "d$e") ;;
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
    (("$a" ::= V "d" + 8 ;;
      ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "$v" ::= BV.band 32 (V "x") 4294967287 ;;
     "$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "$v" ::= 0 ;;
    "$a" ::= V "d" + 32 ;;
    ASSERT (V "d$b" <=? V "d" + 32 &&? V "d" + 32 + 2 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (BV.band 32 (V "mask") 64) (V "fr") !=? 0) ("own" ::= 1) ("own" ::= 0)) ;;
  WHEN (V "own" ==? 1) (
    ("$a" ::= V "d" + 304 ;;
     ASSERT (V "d$b" <=? V "d" + 304 &&? V "d" + 304 + 8 <=? V "d$e") ;;
     "t" ::= A "mem" (V "$a") ;;
     "t$b" ::= A "mbase" (V "$a") ;;
     "t$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "t" !=? 0) (
      "i" ::= 0 ;;
      ("$a" ::= V "d" + 4 ;;
       ASSERT (V "d$b" <=? V "d" + 4 &&? V "d" + 4 + 4 <=? V "d$e") ;;
       "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHILE (V "i" <? V "n") (
        ("$a" ::= V "d" + 304 ;;
         ASSERT (V "d$b" <=? V "d" + 304 &&? V "d" + 304 + 8 <=? V "d$e") ;;
         "t" ::= A "mem" (V "$a") ;;
         "t$b" ::= A "mbase" (V "$a") ;;
         "t$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "t" + 8 * V "i" ;;
         ASSERT (V "t$b" <=? V "t" + 8 * V "i" &&? V "t" + 8 * V "i" + 8 <=? V "t$e") ;;
         "q" ::= A "mem" (V "$a") ;;
         "q$b" ::= A "mbase" (V "$a") ;;
         "q$e" ::= A "mend" (V "$a")) ;;
        CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
        "i" ::= V "i" + 1 ;;
        "$a" ::= V "d" + 4 ;;
        ASSERT (V "d$b" <=? V "d" + 4 &&? V "d" + 4 + 4 <=? V "d$e") ;;
        "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      ("$a" ::= V "d" + 304 ;;
       ASSERT (V "d$b" <=? V "d" + 304 &&? V "d" + 304 + 8 <=? V "d$e") ;;
       "q" ::= A "mem" (V "$a") ;;
       "q$b" ::= A "mbase" (V "$a") ;;
       "q$e" ::= A "mend" (V "$a")) ;;
      CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
      ("q" ::= 0 ;;
       "q$b" ::= 0 ;;
       "q$e" ::= 0) ;;
      "$v" ::= V "q" ;;
      "$a" ::= V "d" + 304 ;;
      ASSERT (V "d$b" <=? V "d" + 304 &&? V "d" + 304 + 8 <=? V "d$e") ;;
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
    ("$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= BV.band 32 (V "x") 4294934527 ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  WHEN (V "k" !=? -1) ("mask" ::= BV.band 32 (V "mask") (4294967295 - 16928)) ;;
  ("$a" ::= V "d" + 252 ;;
   ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
   "fr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "$v" ::= BV.band 32 (V "fr") (BV.xor 32 (V "mask") 4294967295) ;;
  "$a" ::= V "d" + 252 ;;
  ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def mk_descBody : Cmd :=
  CALL "calloc" [1, 352] ;;
  ("d" ::= G "ret_calloc" + 0 ;;
   "d$b" ::= G "ret_calloc$b" ;;
   "d$e" ::= G "ret_calloc$e") ;;
  (G "ret_mk_desc" ::= V "d" + 0 ;;
   G "ret_mk_desc$b" ::= V "d$b" ;;
   G "ret_mk_desc$e" ::= V "d$e") ;;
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

/-- Storing foreign chunks in an image description.
A foreign chunk is a 32-byte record: 5 name bytes (the last stored as 0),
its data (pointer, 8), the data size (64 bits, 16) and its position code
(byte, 24; 1, 2 or 8).

* `pos_chk(c, p)`: keeps the bits 0x0b of `p`; when none is left in an
 encoding context (mode without 0x8000), a soft report (flag 0x200000)
 and the context's own stage bits instead; `fail` when still none; then
 only the highest bit.
* `put_unk(c, d, src, k)`: for `k > 0` records at `src`: grows the table by
 `k` zeroed records (`m_rearr`; a level-1 report when that fails), sets
 release bit 0x200, then per record copies the name, the checked position
 and a fresh copy of the data (no data for size 0; a level-1 report and
 the record skipped when out of memory), counting each stored record; the
 previous table is released last.
* `pos_set(c, d, i, p)`: for a stored record `i`, sets its position to
 `pos_chk(p)`, where a `p` without bits 0x0b first gives a soft report
 (flag 0x400000) and becomes 8 when it has bit 4, else 1.

The harness: the context's flags from bits 0 to 2 of `in[0]` (0x400000,
0x200000, 0x100000), its mode 0x8000 from bit 3 and its stage bits `(in[0]
>> 4) & 0x0b`; `k = 1 + in[1] % 4` zeroed source records filled from `in +
3` while bytes remain: 5 name bytes (as many as remain), a position byte (0
when none), a size byte (0 when none) % 9 and that many fresh data bytes,
byte `t` = `in[(i + t) % n]` with `i` the position after the size byte.
Calls `put_unk(src, k)`, `pos_set(in[2] % 6 - 1, in[2] >> 3)`,
`put_unk(src, 1)`. Printed: the count and the release bits, then per stored
record its name bytes, position, size and data (or "-"); then the parts
are released (`ds_drop(0x200, 0)`, then all), and the valid and release
bits printed. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_m_base" : GVar), ("ret_m_base$b" : GVar), ("ret_m_base$e" : GVar), ("ret_m_must" : GVar), ("ret_m_must$b" : GVar), ("ret_m_must$e" : GVar), ("ret_m_zero" : GVar), ("ret_m_zero$b" : GVar), ("ret_m_zero$e" : GVar), ("ret_m_try" : GVar), ("ret_m_try$b" : GVar), ("ret_m_try$e" : GVar), ("ret_m_arr_chk" : GVar), ("ret_m_arr_chk$b" : GVar), ("ret_m_arr_chk$e" : GVar), ("ret_m_arr" : GVar), ("ret_m_arr$b" : GVar), ("ret_m_arr$e" : GVar), ("ret_m_rearr" : GVar), ("ret_m_rearr$b" : GVar), ("ret_m_rearr$e" : GVar), ("ret_mk_desc" : GVar), ("ret_mk_desc$b" : GVar), ("ret_mk_desc$e" : GVar), ("ret_cat_cap" : GVar), ("ret_num_str" : GVar), ("ret_num_str$b" : GVar), ("ret_num_str$e" : GVar), ("g_dig" : GVar), ("g_dig$b" : GVar), ("g_dig$e" : GVar), ("g_par" : GVar), ("g_par$b" : GVar), ("g_par$e" : GVar), ("ret_mk_str" : GVar), ("ret_mk_str$b" : GVar), ("ret_mk_str$e" : GVar), ("ret_mk_stars" : GVar), ("ret_mk_stars$b" : GVar), ("ret_mk_stars$e" : GVar), ("ret_mk_ctx" : GVar), ("ret_mk_ctx$b" : GVar), ("ret_mk_ctx$e" : GVar), ("ret_mk_t8" : GVar), ("ret_mk_t8$b" : GVar), ("ret_mk_t8$e" : GVar), ("ret_mk_t16" : GVar), ("ret_mk_t16$b" : GVar), ("ret_mk_t16$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_ta" : GVar), ("h_ta$b" : GVar), ("h_ta$e" : GVar), ("h_tb" : GVar), ("h_tb$b" : GVar), ("h_tb$e" : GVar), ("h_tc" : GVar), ("h_tc$b" : GVar), ("h_tc$e" : GVar), ("h_td" : GVar), ("h_td$b" : GVar), ("h_td$e" : GVar), ("h_te" : GVar), ("h_te$b" : GVar), ("h_te$e" : GVar), ("h_tf" : GVar), ("h_tf$b" : GVar), ("h_tf$e" : GVar), ("h_sh" : GVar), ("g_jmp" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_ar" : GVar), ("h_ar$b" : GVar), ("h_ar$e" : GVar), ("h_q" : GVar), ("h_q$b" : GVar), ("h_q$e" : GVar), ("h_sv" : GVar), ("h_sv$b" : GVar), ("h_sv$e" : GVar), ("ret_pos_chk" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_n" : GVar), ("h_f" : GVar), ("h_v2" : GVar), ("h_f2" : GVar)]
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
    (("main", proc [] ["x", "y", "z", "k", "j", "i", "t", "sz", "fl", "m", "$a", "$v"] mainBody) : PName × Proc),
    (("pos_chk", proc ["c", "c$b", "c$e", "p"] ["x", "$a", "$v"] pos_chkBody) : PName × Proc),
    (("put_unk", proc ["c", "c$b", "c$e", "d", "d$b", "d$e", "src", "src$b", "src$e", "k"] [("np" : Var), ("np$b" : Var), ("np$e" : Var), ("prv" : Var), ("prv$b" : Var), ("prv$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("sd" : Var), ("sd$b" : Var), ("sd$e" : Var), ("n" : Var), ("x" : Var), ("sz" : Var), ("$a" : Var), ("$v" : Var)] put_unkBody) : PName × Proc),
    (("pos_set", proc ["c", "c$b", "c$e", "d", "d$b", "d$e", "i", "p"] ["t", "t$b", "t$e", "n", "$a", "$v"] pos_setBody) : PName × Proc),
    (("m_base", proc ["c", "c$b", "c$e", "n"] ["f", "f$b", "f$e", "$a", "$v"] m_baseBody) : PName × Proc),
    (("m_free", proc ["c", "c$b", "c$e", "p", "p$b", "p$e"] ["f", "f$b", "f$e", "$a", "$v"] m_freeBody) : PName × Proc),
    (("m_arr_chk", proc ["c", "c$b", "c$e", "k", "es"] ["r", "r$b", "r$e", "$a", "$v"] m_arr_chkBody) : PName × Proc),
    (("m_rearr", proc ["c", "c$b", "c$e", "prv", "prv$b", "prv$e", "ko", "ka", "es"] ["nw", "nw$b", "nw$e", "q", "q$b", "q$e", "$a", "$v"] m_rearrBody) : PName × Proc),
    (("app_soft", proc ["c", "c$b", "c$e"] ["x", "$a", "$v"] app_softBody) : PName × Proc),
    (("app_err", proc ["c", "c$b", "c$e"] ["x", "$a", "$v"] app_errBody) : PName × Proc),
    (("ck_mild", proc ["c", "c$b", "c$e"] ["$a", "$v"] ck_mildBody) : PName × Proc),
    (("ck_err", proc ["c", "c$b", "c$e"] ["$a", "$v"] ck_errBody) : PName × Proc),
    (("ck_soft", proc ["c", "c$b", "c$e"] ["x", "$a", "$v"] ck_softBody) : PName × Proc),
    (("ck_report", proc ["c", "c$b", "c$e", "lvl"] ["x", "$a", "$v"] ck_reportBody) : PName × Proc),
    (("ds_drop", proc ["c", "c$b", "c$e", "d", "d$b", "d$e", "mask", "k"] ["q", "q$b", "q$e", "t", "t$b", "t$e", "e", "e$b", "e$e", "fr", "own", "i", "n", "x", "$a", "$v"] ds_dropBody) : PName × Proc),
    (("mk_desc", proc [] ["d", "d$b", "d$e", "$a", "$v"] mk_descBody) : PName × Proc),
    (("note", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["f", "f$b", "f$e", "$a", "$v"] noteBody) : PName × Proc),
    (("note_sink", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["$a", "$v"] note_sinkBody) : PName × Proc),
    (("note_default", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["$a", "$v"] note_defaultBody) : PName × Proc),
    (("fail", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["f", "f$b", "f$e", "$a", "$v"] failBody) : PName × Proc),
    (("fail_sink", proc ["c", "c$b", "c$e", "m", "m$b", "m$e"] ["$a", "$v"] fail_sinkBody) : PName × Proc),
    (("mk_ctx", proc [] ["c", "c$b", "c$e", "f", "f$b", "f$e", "$a", "$v"] mk_ctxBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `16384` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 16384 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T7260
