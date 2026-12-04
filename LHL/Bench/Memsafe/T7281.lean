/-
  memsafe benchmark `memsafe_7281`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7281Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7281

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
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "mk_ctx" [] ;;
    (G "h_c" ::= G "ret_mk_ctx" + 0 ;;
     G "h_c$b" ::= G "ret_mk_ctx$b" ;;
     G "h_c$e" ::= G "ret_mk_ctx$e") ;;
    CALL "mk_desc" [] ;;
    (G "h_d" ::= G "ret_mk_desc" + 0 ;;
     G "h_d$b" ::= G "ret_mk_desc$b" ;;
     G "h_d$e" ::= G "ret_mk_desc$e") ;;
    "k" ::= 1 + BV.lshr 32 (V "x") 4 % 4 ;;
    CALL "calloc" [V "k", 56] ;;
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
      IF (BV.band 32 (V "x") 8 !=? 0) (
        "$v" ::= 32768 ;;
        "$a" ::= G "h_c" + 300 ;;
        ASSERT (G "h_c$b" <=? G "h_c" + 300 &&? G "h_c" + 300 + 4 <=? G "h_c$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) (
        "$v" ::= 0 ;;
        "$a" ::= G "h_c" + 300 ;;
        ASSERT (G "h_c$b" <=? G "h_c" + 300 &&? G "h_c" + 300 + 4 <=? G "h_c$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
      "i" ::= 1 ;;
      "j" ::= 0 ;;
      WHILE (V "j" <? V "k" &&? V "i" <? G "$n" &&? G "h_nomem" ==? 0) (
        ("$a" ::= G "$in" + V "i" ;;
         ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
         "b" ::= A "mem" (V "$a") + 256 * 0) ;;
        "i" ::= V "i" + 1 ;;
        ("$v" ::= V "b" % 7 - 3 ;;
         "$a" ::= G "h_ar" + 56 * V "j" ;;
         ASSERT (G "h_ar$b" <=? G "h_ar" + 56 * V "j" &&? G "h_ar" + 56 * V "j" + 4 <=? G "h_ar$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        WHEN (V "i" <? G "$n") (
          ("$a" ::= G "$in" + V "i" ;;
           ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
           "l" ::= A "mem" (V "$a") + 256 * 0) ;;
          "i" ::= V "i" + 1 ;;
          "l" ::= V "l" % 32 ;;
          WHEN (V "l" <? 24) (
            IF (V "l" <? G "$n" - V "i") ("m" ::= V "l") ("m" ::= G "$n" - V "i") ;;
            CALL "mk_str" [G "$in" + V "i", G "$in$b", G "$in$e", V "m"] ;;
            (G "h_q" ::= G "ret_mk_str" + 0 ;;
             G "h_q$b" ::= G "ret_mk_str$b" ;;
             G "h_q$e" ::= G "ret_mk_str$e") ;;
            ("$v" ::= G "h_q" ;;
             "$a" ::= G "h_ar" + (56 * V "j" + 8) ;;
             ASSERT (G "h_ar$b" <=? G "h_ar" + (56 * V "j" + 8) &&? G "h_ar" + (56 * V "j" + 8) + 8 <=? G "h_ar$e") ;;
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
            IF (G "h_q" ==? 0) (G "h_nomem" ::= 1) ("i" ::= V "i" + V "m"))) ;;
        WHEN (G "h_nomem" ==? 0) (
          WHEN (V "i" <? G "$n") (
            ("$a" ::= G "$in" + V "i" ;;
             ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
             "l" ::= A "mem" (V "$a") + 256 * 0) ;;
            "i" ::= V "i" + 1 ;;
            "l" ::= V "l" % 32 ;;
            WHEN (V "l" <? 24) (
              IF (V "l" <? G "$n" - V "i") ("m" ::= V "l") ("m" ::= G "$n" - V "i") ;;
              CALL "mk_str" [G "$in" + V "i", G "$in$b", G "$in$e", V "m"] ;;
              (G "h_q" ::= G "ret_mk_str" + 0 ;;
               G "h_q$b" ::= G "ret_mk_str$b" ;;
               G "h_q$e" ::= G "ret_mk_str$e") ;;
              ("$v" ::= G "h_q" ;;
               "$a" ::= G "h_ar" + (56 * V "j" + 16) ;;
               ASSERT (G "h_ar$b" <=? G "h_ar" + (56 * V "j" + 16) &&? G "h_ar" + (56 * V "j" + 16) + 8 <=? G "h_ar$e") ;;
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
              IF (G "h_q" ==? 0) (G "h_nomem" ::= 1) ("i" ::= V "i" + V "m")))) ;;
        WHEN (G "h_nomem" ==? 0) (
          WHEN (V "i" <? G "$n") (
            ("$a" ::= G "$in" + V "i" ;;
             ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
             "l" ::= A "mem" (V "$a") + 256 * 0) ;;
            "i" ::= V "i" + 1 ;;
            "l" ::= V "l" % 32 ;;
            WHEN (V "l" <? 24) (
              IF (V "l" <? G "$n" - V "i") ("m" ::= V "l") ("m" ::= G "$n" - V "i") ;;
              CALL "mk_str" [G "$in" + V "i", G "$in$b", G "$in$e", V "m"] ;;
              (G "h_q" ::= G "ret_mk_str" + 0 ;;
               G "h_q$b" ::= G "ret_mk_str$b" ;;
               G "h_q$e" ::= G "ret_mk_str$e") ;;
              ("$v" ::= G "h_q" ;;
               "$a" ::= G "h_ar" + (56 * V "j" + 40) ;;
               ASSERT (G "h_ar$b" <=? G "h_ar" + (56 * V "j" + 40) &&? G "h_ar" + (56 * V "j" + 40) + 8 <=? G "h_ar$e") ;;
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
              IF (G "h_q" ==? 0) (G "h_nomem" ::= 1) ("i" ::= V "i" + V "m")))) ;;
        WHEN (G "h_nomem" ==? 0) (
          WHEN (V "i" <? G "$n") (
            ("$a" ::= G "$in" + V "i" ;;
             ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
             "l" ::= A "mem" (V "$a") + 256 * 0) ;;
            "i" ::= V "i" + 1 ;;
            "l" ::= V "l" % 32 ;;
            WHEN (V "l" <? 24) (
              IF (V "l" <? G "$n" - V "i") ("m" ::= V "l") ("m" ::= G "$n" - V "i") ;;
              CALL "mk_str" [G "$in" + V "i", G "$in$b", G "$in$e", V "m"] ;;
              (G "h_q" ::= G "ret_mk_str" + 0 ;;
               G "h_q$b" ::= G "ret_mk_str$b" ;;
               G "h_q$e" ::= G "ret_mk_str$e") ;;
              ("$v" ::= G "h_q" ;;
               "$a" ::= G "h_ar" + (56 * V "j" + 48) ;;
               ASSERT (G "h_ar$b" <=? G "h_ar" + (56 * V "j" + 48) &&? G "h_ar" + (56 * V "j" + 48) + 8 <=? G "h_ar$e") ;;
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
              IF (G "h_q" ==? 0) (G "h_nomem" ::= 1) ("i" ::= V "i" + V "m")))) ;;
        "j" ::= V "j" + 1) ;;
      WHEN (G "h_nomem" ==? 0) (
        CALL "put_note" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_ar" + 0, G "h_ar$b", G "h_ar$e", V "k"] ;;
        G "h_r1" ::= G "ret_put_note" ;;
        WHEN (G "g_jmp" ==? 0) (
          CALL "put_note" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_ar" + 0, G "h_ar$b", G "h_ar$e", V "k"] ;;
          G "h_r2" ::= G "ret_put_note") ;;
        WHEN (G "g_jmp" ==? 0) (
          CALL "put_note" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_ar" + 0, G "h_ar$b", G "h_ar$e", V "k"] ;;
          G "h_r3" ::= G "ret_put_note") ;;
        WHEN (G "g_jmp" ==? 0) (
          (("$a" ::= G "h_d" + 108 ;;
            ASSERT (G "h_d$b" <=? G "h_d" + 108 &&? G "h_d" + 108 + 4 <=? G "h_d$e") ;;
            G "h_n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (G "h_n" >=? 2147483648) (G "h_n" ::= G "h_n" - 4294967296)) ;;
          (("$a" ::= G "h_d" + 112 ;;
            ASSERT (G "h_d$b" <=? G "h_d" + 112 &&? G "h_d" + 112 + 4 <=? G "h_d$e") ;;
            G "h_mt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (G "h_mt" >=? 2147483648) (G "h_mt" ::= G "h_mt" - 4294967296)) ;;
          ("$a" ::= G "h_d" + 252 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 252 &&? G "h_d" + 252 + 4 <=? G "h_d$e") ;;
           G "h_f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          CALL "malloc" [56 * G "h_n"] ;;
          (G "h_sv" ::= G "ret_malloc" + 0 ;;
           G "h_sv$b" ::= G "ret_malloc$b" ;;
           G "h_sv$e" ::= G "ret_malloc$e") ;;
          IF (G "h_sv" ==? 0) (
            G "h_nomem" ::= 1) (
            ("$a" ::= G "h_d" + 120 ;;
             ASSERT (G "h_d$b" <=? G "h_d" + 120 &&? G "h_d" + 120 + 8 <=? G "h_d$e") ;;
             G "h_q" ::= A "mem" (V "$a") ;;
             G "h_q$b" ::= A "mbase" (V "$a") ;;
             G "h_q$e" ::= A "mend" (V "$a")) ;;
            CALL "memcpy" [G "h_sv" + 0, G "h_sv$b", G "h_sv$e", G "h_q" + 0, G "h_q$b", G "h_q$e", 56 * G "h_n"] ;;
            CALL "ds_drop" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", 16384, 0] ;;
            CALL "ds_drop" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", 65535, -1] ;;
            ("$a" ::= G "h_d" + 8 ;;
             ASSERT (G "h_d$b" <=? G "h_d" + 8 &&? G "h_d" + 8 + 4 <=? G "h_d$e") ;;
             G "h_v2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            "$a" ::= G "h_d" + 252 ;;
            ASSERT (G "h_d$b" <=? G "h_d" + 252 &&? G "h_d" + 252 + 4 <=? G "h_d$e") ;;
            G "h_f2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0))))))))

def put_noteBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "d" ==? 0 ||? V "k" <=? 0 ||? V "src" ==? 0) (
    G "ret_put_note" ::= 0 ;;
    RET) ;;
  ("prv" ::= 0 ;;
   "prv$b" ::= 0 ;;
   "prv$e" ::= 0) ;;
  (("$a" ::= V "d" + 112 ;;
    ASSERT (V "d$b" <=? V "d" + 112 &&? V "d" + 112 + 4 <=? V "d$e") ;;
    "mt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "mt" >=? 2147483648) ("mt" ::= V "mt" - 4294967296)) ;;
  (("$a" ::= V "d" + 108 ;;
    ASSERT (V "d$b" <=? V "d" + 108 &&? V "d" + 108 + 4 <=? V "d$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
  WHEN (V "mt" - V "n" <? V "k") (
    "on" ::= V "n" ;;
    "mt" ::= V "on" ;;
    ("nt" ::= 0 ;;
     "nt$b" ::= 0 ;;
     "nt$e" ::= 0) ;;
    WHEN (V "k" <=? 2147483647 - V "mt") (
      "mt" ::= V "mt" + V "k" ;;
      IF (V "mt" <? 2147483647 - 8) (
        "mt" ::= BV.band 32 (V "mt" + 8) 4294967288) (
        "mt" ::= 2147483647) ;;
      ("$a" ::= V "d" + 120 ;;
       ASSERT (V "d$b" <=? V "d" + 120 &&? V "d" + 120 + 8 <=? V "d$e") ;;
       "q" ::= A "mem" (V "$a") ;;
       "q$b" ::= A "mbase" (V "$a") ;;
       "q$e" ::= A "mend" (V "$a")) ;;
      CALL "m_rearr" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e", V "on", V "mt" - V "on", 56] ;;
      WHEN (G "g_jmp" ==? 1) RET ;;
      "nt" ::= G "ret_m_rearr" + 0 ;;
      "nt$b" ::= G "ret_m_rearr$b" ;;
      "nt$e" ::= G "ret_m_rearr$e") ;;
    WHEN (V "nt" ==? 0) (
      CALL "ck_report" [V "c" + 0, V "c$b", V "c$e", 1] ;;
      WHEN (G "g_jmp" ==? 1) RET ;;
      G "ret_put_note" ::= 1 ;;
      RET) ;;
    ("$a" ::= V "d" + 120 ;;
     ASSERT (V "d$b" <=? V "d" + 120 &&? V "d" + 120 + 8 <=? V "d$e") ;;
     "prv" ::= A "mem" (V "$a") ;;
     "prv$b" ::= A "mbase" (V "$a") ;;
     "prv$e" ::= A "mend" (V "$a")) ;;
    ("$v" ::= V "nt" ;;
     "$a" ::= V "d" + 120 ;;
     ASSERT (V "d$b" <=? V "d" + 120 &&? V "d" + 120 + 8 <=? V "d$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "nt$b" ;;
     "mend"⟦V "$a"⟧ ::= V "nt$e" ;;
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
    ("$v" ::= BV.bor 32 (V "x") 16384 ;;
     "$a" ::= V "d" + 252 ;;
     ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "$v" ::= V "mt" ;;
    "$a" ::= V "d" + 112 ;;
    ASSERT (V "d$b" <=? V "d" + 112 &&? V "d" + 112 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    (("$a" ::= V "d" + 108 ;;
      ASSERT (V "d$b" <=? V "d" + 108 &&? V "d" + 108 + 4 <=? V "d$e") ;;
      "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
    ("$a" ::= V "d" + 120 ;;
     ASSERT (V "d$b" <=? V "d" + 120 &&? V "d" + 120 + 8 <=? V "d$e") ;;
     "tp" ::= A "mem" (V "$a") ;;
     "tp$b" ::= A "mbase" (V "$a") ;;
     "tp$e" ::= A "mend" (V "$a")) ;;
    ("tp" ::= V "tp" + 56 * V "n" ;;
     "tp$b" ::= V "tp$b" ;;
     "tp$e" ::= V "tp$e") ;;
    ("e" ::= V "src" + 56 * V "i" ;;
     "e$b" ::= V "src$b" ;;
     "e$e" ::= V "src$e") ;;
    ("$a" ::= V "e" + 8 ;;
     ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
     "s" ::= A "mem" (V "$a") ;;
     "s$b" ::= A "mbase" (V "$a") ;;
     "s$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "s" !=? 0) (
      (("$a" ::= V "e" + 0 ;;
        ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 4 <=? V "e$e") ;;
        "cm" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "cm" >=? 2147483648) ("cm" ::= V "cm" - 4294967296)) ;;
      IF (V "cm" <? -1 ||? V "cm" >=? 3) (
        CALL "ck_report" [V "c" + 0, V "c$b", V "c$e", 1] ;;
        WHEN (G "g_jmp" ==? 1) RET) (
        (("$a" ::= V "e" + 8 ;;
          ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
          "s" ::= A "mem" (V "$a") ;;
          "s$b" ::= A "mbase" (V "$a") ;;
          "s$e" ::= A "mend" (V "$a")) ;;
         IF (V "s" !=? 0) (
           CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
           "kl" ::= G "ret_strlen") (
           "kl" ::= 0)) ;;
        IF (V "cm" <=? 0) (
          "ll" ::= 0 ;;
          "lkl" ::= 0) (
          (("$a" ::= V "e" + 40 ;;
            ASSERT (V "e$b" <=? V "e" + 40 &&? V "e" + 40 + 8 <=? V "e$e") ;;
            "s" ::= A "mem" (V "$a") ;;
            "s$b" ::= A "mbase" (V "$a") ;;
            "s$e" ::= A "mend" (V "$a")) ;;
           IF (V "s" !=? 0) (
             CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
             "ll" ::= G "ret_strlen") (
             "ll" ::= 0)) ;;
          ("$a" ::= V "e" + 48 ;;
           ASSERT (V "e$b" <=? V "e" + 48 &&? V "e" + 48 + 8 <=? V "e$e") ;;
           "s" ::= A "mem" (V "$a") ;;
           "s$b" ::= A "mbase" (V "$a") ;;
           "s$e" ::= A "mend" (V "$a")) ;;
          IF (V "s" !=? 0) (
            CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
            "lkl" ::= G "ret_strlen") (
            "lkl" ::= 0)) ;;
        ("$a" ::= V "e" + 16 ;;
         ASSERT (V "e$b" <=? V "e" + 16 &&? V "e" + 16 + 8 <=? V "e$e") ;;
         "s" ::= A "mem" (V "$a") ;;
         "s$b" ::= A "mbase" (V "$a") ;;
         "s$e" ::= A "mend" (V "$a")) ;;
        "em" ::= 0 ;;
        IF (V "s" ==? 0) (
          "em" ::= 1) (
          ("$a" ::= V "s" + 0 ;;
           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "x" ==? 0) ("em" ::= 1)) ;;
        IF (V "em" ==? 1) (
          "tl" ::= 0 ;;
          IF (V "cm" >? 0) (
            "$v" ::= 1 ;;
            "$a" ::= V "tp" + 0 ;;
            ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP) (
            "$v" ::= -1 ;;
            "$a" ::= V "tp" + 0 ;;
            ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP)) (
          (("$a" ::= V "e" + 16 ;;
            ASSERT (V "e$b" <=? V "e" + 16 &&? V "e" + 16 + 8 <=? V "e$e") ;;
            "s" ::= A "mem" (V "$a") ;;
            "s$b" ::= A "mbase" (V "$a") ;;
            "s$e" ::= A "mend" (V "$a")) ;;
           IF (V "s" !=? 0) (
             CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
             "tl" ::= G "ret_strlen") (
             "tl" ::= 0)) ;;
          "$v" ::= V "cm" ;;
          "$a" ::= V "tp" + 0 ;;
          ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
        CALL "m_base" [V "c" + 0, V "c$b", V "c$e", V "kl" + V "tl" + V "ll" + V "lkl" + 4] ;;
        ("q" ::= G "ret_m_base" + 0 ;;
         "q$b" ::= G "ret_m_base$b" ;;
         "q$e" ::= G "ret_m_base$e") ;;
        ("$v" ::= V "q" ;;
         "$a" ::= V "tp" + 8 ;;
         ASSERT (V "tp$b" <=? V "tp" + 8 &&? V "tp" + 8 + 8 <=? V "tp$e") ;;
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
          WHEN (G "g_jmp" ==? 1) RET ;;
          CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "prv" + 0, V "prv$b", V "prv$e"] ;;
          G "ret_put_note" ::= 1 ;;
          RET) (
          ("$a" ::= V "e" + 8 ;;
           ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
           "s" ::= A "mem" (V "$a") ;;
           "s$b" ::= A "mbase" (V "$a") ;;
           "s$e" ::= A "mend" (V "$a")) ;;
          CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "s" + 0, V "s$b", V "s$e", V "kl"] ;;
          ("$v" ::= 0 ;;
           "$a" ::= V "q" + V "kl" ;;
           ASSERT (V "q$b" <=? V "q" + V "kl" &&? V "q" + V "kl" + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          IF (V "cm" >? 0) (
            ("r" ::= V "q" + (V "kl" + 1) ;;
             "r$b" ::= V "q$b" ;;
             "r$e" ::= V "q$e") ;;
            ("$v" ::= V "r" ;;
             "$a" ::= V "tp" + 40 ;;
             ASSERT (V "tp$b" <=? V "tp" + 40 &&? V "tp" + 40 + 8 <=? V "tp$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "r$b" ;;
             "mend"⟦V "$a"⟧ ::= V "r$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
            ("$a" ::= V "e" + 40 ;;
             ASSERT (V "e$b" <=? V "e" + 40 &&? V "e" + 40 + 8 <=? V "e$e") ;;
             "s" ::= A "mem" (V "$a") ;;
             "s$b" ::= A "mbase" (V "$a") ;;
             "s$e" ::= A "mend" (V "$a")) ;;
            CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "s" + 0, V "s$b", V "s$e", V "ll"] ;;
            ("$v" ::= 0 ;;
             "$a" ::= V "r" + V "ll" ;;
             ASSERT (V "r$b" <=? V "r" + V "ll" &&? V "r" + V "ll" + 1 <=? V "r$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("r" ::= V "r" + (V "ll" + 1) ;;
             "r$b" ::= V "r$b" ;;
             "r$e" ::= V "r$e") ;;
            ("$v" ::= V "r" ;;
             "$a" ::= V "tp" + 48 ;;
             ASSERT (V "tp$b" <=? V "tp" + 48 &&? V "tp" + 48 + 8 <=? V "tp$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "r$b" ;;
             "mend"⟦V "$a"⟧ ::= V "r$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
            ("$a" ::= V "e" + 48 ;;
             ASSERT (V "e$b" <=? V "e" + 48 &&? V "e" + 48 + 8 <=? V "e$e") ;;
             "s" ::= A "mem" (V "$a") ;;
             "s$b" ::= A "mbase" (V "$a") ;;
             "s$e" ::= A "mend" (V "$a")) ;;
            CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "s" + 0, V "s$b", V "s$e", V "lkl"] ;;
            ("$v" ::= 0 ;;
             "$a" ::= V "r" + V "lkl" ;;
             ASSERT (V "r$b" <=? V "r" + V "lkl" &&? V "r" + V "lkl" + 1 <=? V "r$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("r" ::= V "r" + (V "lkl" + 1) ;;
             "r$b" ::= V "r$b" ;;
             "r$e" ::= V "r$e") ;;
            "$v" ::= V "r" ;;
            "$a" ::= V "tp" + 16 ;;
            ASSERT (V "tp$b" <=? V "tp" + 16 &&? V "tp" + 16 + 8 <=? V "tp$e") ;;
            "mbase"⟦V "$a"⟧ ::= V "r$b" ;;
            "mend"⟦V "$a"⟧ ::= V "r$e" ;;
            "mem"⟦V "$a"⟧ ::= V "$v" ;;
            "mem"⟦V "$a" + 1⟧ ::= 0 ;;
            "mem"⟦V "$a" + 2⟧ ::= 0 ;;
            "mem"⟦V "$a" + 3⟧ ::= 0 ;;
            "mem"⟦V "$a" + 4⟧ ::= 0 ;;
            "mem"⟦V "$a" + 5⟧ ::= 0 ;;
            "mem"⟦V "$a" + 6⟧ ::= 0 ;;
            "mem"⟦V "$a" + 7⟧ ::= 0 ;;
            SKIP) (
            ("r" ::= 0 ;;
             "r$b" ::= 0 ;;
             "r$e" ::= 0) ;;
            ("$v" ::= V "r" ;;
             "$a" ::= V "tp" + 40 ;;
             ASSERT (V "tp$b" <=? V "tp" + 40 &&? V "tp" + 40 + 8 <=? V "tp$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "r$b" ;;
             "mend"⟦V "$a"⟧ ::= V "r$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
            ("$v" ::= V "r" ;;
             "$a" ::= V "tp" + 48 ;;
             ASSERT (V "tp$b" <=? V "tp" + 48 &&? V "tp" + 48 + 8 <=? V "tp$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "r$b" ;;
             "mend"⟦V "$a"⟧ ::= V "r$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
            ("r" ::= V "q" + (V "kl" + 1) ;;
             "r$b" ::= V "q$b" ;;
             "r$e" ::= V "q$e") ;;
            "$v" ::= V "r" ;;
            "$a" ::= V "tp" + 16 ;;
            ASSERT (V "tp$b" <=? V "tp" + 16 &&? V "tp" + 16 + 8 <=? V "tp$e") ;;
            "mbase"⟦V "$a"⟧ ::= V "r$b" ;;
            "mend"⟦V "$a"⟧ ::= V "r$e" ;;
            "mem"⟦V "$a"⟧ ::= V "$v" ;;
            "mem"⟦V "$a" + 1⟧ ::= 0 ;;
            "mem"⟦V "$a" + 2⟧ ::= 0 ;;
            "mem"⟦V "$a" + 3⟧ ::= 0 ;;
            "mem"⟦V "$a" + 4⟧ ::= 0 ;;
            "mem"⟦V "$a" + 5⟧ ::= 0 ;;
            "mem"⟦V "$a" + 6⟧ ::= 0 ;;
            "mem"⟦V "$a" + 7⟧ ::= 0 ;;
            SKIP) ;;
          ("$a" ::= V "tp" + 16 ;;
           ASSERT (V "tp$b" <=? V "tp" + 16 &&? V "tp" + 16 + 8 <=? V "tp$e") ;;
           "r" ::= A "mem" (V "$a") ;;
           "r$b" ::= A "mbase" (V "$a") ;;
           "r$e" ::= A "mend" (V "$a")) ;;
          WHEN (V "tl" !=? 0) (
            ("$a" ::= V "e" + 16 ;;
             ASSERT (V "e$b" <=? V "e" + 16 &&? V "e" + 16 + 8 <=? V "e$e") ;;
             "s" ::= A "mem" (V "$a") ;;
             "s$b" ::= A "mbase" (V "$a") ;;
             "s$e" ::= A "mend" (V "$a")) ;;
            CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "s" + 0, V "s$b", V "s$e", V "tl"]) ;;
          ("$v" ::= 0 ;;
           "$a" ::= V "r" + V "tl" ;;
           ASSERT (V "r$b" <=? V "r" + V "tl" &&? V "r" + V "tl" + 1 <=? V "r$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          (("$a" ::= V "tp" + 0 ;;
            ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
          IF (V "x" >? 0) (
            ("$v" ::= 0 ;;
             "$a" ::= V "tp" + 24 ;;
             ASSERT (V "tp$b" <=? V "tp" + 24 &&? V "tp" + 24 + 8 <=? V "tp$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            "$v" ::= V "tl" ;;
            "$a" ::= V "tp" + 32 ;;
            ASSERT (V "tp$b" <=? V "tp" + 32 &&? V "tp" + 32 + 8 <=? V "tp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
            "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
            "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
            "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
            SKIP) (
            ("$v" ::= V "tl" ;;
             "$a" ::= V "tp" + 24 ;;
             ASSERT (V "tp$b" <=? V "tp" + 24 &&? V "tp" + 24 + 8 <=? V "tp$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP) ;;
            "$v" ::= 0 ;;
            "$a" ::= V "tp" + 32 ;;
            ASSERT (V "tp$b" <=? V "tp" + 32 &&? V "tp" + 32 + 8 <=? V "tp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
            "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
            "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
            "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
            SKIP) ;;
          (("$a" ::= V "d" + 108 ;;
            ASSERT (V "d$b" <=? V "d" + 108 &&? V "d" + 108 + 4 <=? V "d$e") ;;
            "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
          "$v" ::= V "n" + 1 ;;
          "$a" ::= V "d" + 108 ;;
          ASSERT (V "d$b" <=? V "d" + 108 &&? V "d" + 108 + 4 <=? V "d$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP))) ;;
    "i" ::= V "i" + 1) ;;
  CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "prv" + 0, V "prv$b", V "prv$e"] ;;
  G "ret_put_note" ::= 0 ;;
  RET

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

/-- Adding text entries to an image description (`put_note`, over
the library code). A text entry is a 56-byte record: its kind (signed
32 bits, 0; -3 to 2), the keyword (pointer, 8), the text (pointer, 16), the
plain and the international text lengths (64 bits, 24 and 32), the language
tag and the translated keyword (pointers, 40 and 48).

`put_note(c, d, src, k)`: for `k > 0` records at `src`: when they do not fit
in the room left, the table grows to the count plus `k` rounded up to a
multiple of 8 (`m_rearr`, entries of 56 bytes; on failure a level-1 report
and result 1), release bit 0x4000; then each source record with a keyword
and a kind in -1 .. 2 (else a level-1 report) is stored as one fresh object
holding the keyword, for a kind above 0 the language tag and translated
keyword, and the text, each 0-terminated, with the record's pointers into
it and its lengths (an empty or missing text stores kind 1 or -1); out of
memory gives a level-1 report, releases the previous table and gives 1.
The previous table is released at the end; result 0.

The harness: the context's flags and mode from bits 0 to 3 of `in[0]` (as
the suggested-palette unit); `k = 1 + (in[0] >> 4) % 4` zeroed source
records filled from `in + 1` while bytes remain: a byte `b` (kind `b % 7 -
3`), then keyword, text, language tag and translated keyword, each NULL
when no byte is left or its length byte `L` has `L % 32 >= 24`, else a fresh
0-terminated copy of the next `min(L % 32, left)` bytes. Calls `put_note(src,
k)` three times. Printed: the three results, the count, the room, the
release bits, then per stored entry its kind, keyword, language tag,
translated keyword and text (length and bytes, or "-") and both lengths,
read from a copy of the table taken before `ds_drop(0x4000, 0)`; then, after
`ds_drop(all, -1)`, the valid and release bits. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_m_base" : GVar), ("ret_m_base$b" : GVar), ("ret_m_base$e" : GVar), ("ret_m_must" : GVar), ("ret_m_must$b" : GVar), ("ret_m_must$e" : GVar), ("ret_m_zero" : GVar), ("ret_m_zero$b" : GVar), ("ret_m_zero$e" : GVar), ("ret_m_try" : GVar), ("ret_m_try$b" : GVar), ("ret_m_try$e" : GVar), ("ret_m_arr_chk" : GVar), ("ret_m_arr_chk$b" : GVar), ("ret_m_arr_chk$e" : GVar), ("ret_m_arr" : GVar), ("ret_m_arr$b" : GVar), ("ret_m_arr$e" : GVar), ("ret_m_rearr" : GVar), ("ret_m_rearr$b" : GVar), ("ret_m_rearr$e" : GVar), ("ret_mk_desc" : GVar), ("ret_mk_desc$b" : GVar), ("ret_mk_desc$e" : GVar), ("ret_cat_cap" : GVar), ("ret_num_str" : GVar), ("ret_num_str$b" : GVar), ("ret_num_str$e" : GVar), ("g_dig" : GVar), ("g_dig$b" : GVar), ("g_dig$e" : GVar), ("g_par" : GVar), ("g_par$b" : GVar), ("g_par$e" : GVar), ("ret_mk_str" : GVar), ("ret_mk_str$b" : GVar), ("ret_mk_str$e" : GVar), ("ret_mk_stars" : GVar), ("ret_mk_stars$b" : GVar), ("ret_mk_stars$e" : GVar), ("ret_mk_ctx" : GVar), ("ret_mk_ctx$b" : GVar), ("ret_mk_ctx$e" : GVar), ("ret_mk_t8" : GVar), ("ret_mk_t8$b" : GVar), ("ret_mk_t8$e" : GVar), ("ret_mk_t16" : GVar), ("ret_mk_t16$b" : GVar), ("ret_mk_t16$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_ta" : GVar), ("h_ta$b" : GVar), ("h_ta$e" : GVar), ("h_tb" : GVar), ("h_tb$b" : GVar), ("h_tb$e" : GVar), ("h_tc" : GVar), ("h_tc$b" : GVar), ("h_tc$e" : GVar), ("h_td" : GVar), ("h_td$b" : GVar), ("h_td$e" : GVar), ("h_te" : GVar), ("h_te$b" : GVar), ("h_te$e" : GVar), ("h_tf" : GVar), ("h_tf$b" : GVar), ("h_tf$e" : GVar), ("h_sh" : GVar), ("g_jmp" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_ar" : GVar), ("h_ar$b" : GVar), ("h_ar$e" : GVar), ("h_q" : GVar), ("h_q$b" : GVar), ("h_q$e" : GVar), ("h_sv" : GVar), ("h_sv$b" : GVar), ("h_sv$e" : GVar), ("ret_put_note" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r1" : GVar), ("h_r2" : GVar), ("h_r3" : GVar), ("h_n" : GVar), ("h_mt" : GVar), ("h_f" : GVar), ("h_v2" : GVar), ("h_f2" : GVar)]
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
    (("main", proc [] ["x", "b", "k", "j", "i", "l", "m", "fl", "$a", "$v"] mainBody) : PName × Proc),
    (("put_note", proc ["c", "c$b", "c$e", "d", "d$b", "d$e", "src", "src$b", "src$e", "k"] [("prv" : Var), ("prv$b" : Var), ("prv$e" : Var), ("nt" : Var), ("nt$b" : Var), ("nt$e" : Var), ("tp" : Var), ("tp$b" : Var), ("tp$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("i" : Var), ("on" : Var), ("mt" : Var), ("x" : Var), ("cm" : Var), ("kl" : Var), ("tl" : Var), ("ll" : Var), ("lkl" : Var), ("n" : Var), ("em" : Var), ("$a" : Var), ("$v" : Var)] put_noteBody) : PName × Proc),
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
    (("mk_str", proc ["p", "p$b", "p$e", "k"] ["t", "t$b", "t$e", "$a", "$v"] mk_strBody) : PName × Proc),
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

end LHL.Bench.Memsafe.T7281
