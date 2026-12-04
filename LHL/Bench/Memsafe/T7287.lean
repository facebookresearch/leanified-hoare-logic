/-
  memsafe benchmark `memsafe_7287`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7287Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7287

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
  IF (G "$n" <? 4) (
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
    ("$a" ::= G "$in" + 3 ;;
     ASSERT (G "$in$b" <=? G "$in" + 3 &&? G "$in" + 3 + 1 <=? G "$in$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "mk_ctx" [] ;;
    (G "h_c" ::= G "ret_mk_ctx" + 0 ;;
     G "h_c$b" ::= G "ret_mk_ctx$b" ;;
     G "h_c$e" ::= G "ret_mk_ctx$e") ;;
    CALL "mk_desc" [] ;;
    (G "h_d" ::= G "ret_mk_desc" + 0 ;;
     G "h_d$b" ::= G "ret_mk_desc$b" ;;
     G "h_d$e" ::= G "ret_mk_desc$e") ;;
    IF (G "h_c" ==? 0 ||? G "h_d" ==? 0) (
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
      IF (V "y" >=? 128) ("x0" ::= (V "y" - 256) * 1000) ("x0" ::= V "y" * 1000) ;;
      "x1" ::= V "z" - 100 ;;
      "ty" ::= V "t" % 6 - 1 ;;
      "i" ::= 4 ;;
      ((G "h_pu" ::= 0 ;;
        G "h_pu$b" ::= 0 ;;
        G "h_pu$e" ::= 0) ;;
       WHEN (V "i" <? G "$n") (
         ("$a" ::= G "$in" + V "i" ;;
          ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
          "l" ::= A "mem" (V "$a") + 256 * 0) ;;
         "i" ::= V "i" + 1 ;;
         "l" ::= V "l" % 32 ;;
         WHEN (V "l" <? 24) (
           IF (V "l" <? G "$n" - V "i") ("m" ::= V "l") ("m" ::= G "$n" - V "i") ;;
           CALL "mk_str" [G "$in" + V "i", G "$in$b", G "$in$e", V "m"] ;;
           (G "h_pu" ::= G "ret_mk_str" + 0 ;;
            G "h_pu$b" ::= G "ret_mk_str$b" ;;
            G "h_pu$e" ::= G "ret_mk_str$e") ;;
           IF (G "h_pu" ==? 0) (G "h_nomem" ::= 1) ("i" ::= V "i" + V "m")))) ;;
      ((G "h_un" ::= 0 ;;
        G "h_un$b" ::= 0 ;;
        G "h_un$e" ::= 0) ;;
       WHEN (V "i" <? G "$n") (
         ("$a" ::= G "$in" + V "i" ;;
          ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
          "l" ::= A "mem" (V "$a") + 256 * 0) ;;
         "i" ::= V "i" + 1 ;;
         "l" ::= V "l" % 32 ;;
         WHEN (V "l" <? 24) (
           IF (V "l" <? G "$n" - V "i") ("m" ::= V "l") ("m" ::= G "$n" - V "i") ;;
           CALL "mk_str" [G "$in" + V "i", G "$in$b", G "$in$e", V "m"] ;;
           (G "h_un" ::= G "ret_mk_str" + 0 ;;
            G "h_un$b" ::= G "ret_mk_str$b" ;;
            G "h_un$e" ::= G "ret_mk_str$e") ;;
           IF (G "h_un" ==? 0) (G "h_nomem" ::= 1) ("i" ::= V "i" + V "m")))) ;;
      "k" ::= 0 ;;
      (G "h_pr" ::= 0 ;;
       G "h_pr$b" ::= 0 ;;
       G "h_pr$e" ::= 0) ;;
      WHEN (V "i" <? G "$n") (
        ("$a" ::= G "$in" + V "i" ;;
         ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
         "p" ::= A "mem" (V "$a") + 256 * 0) ;;
        "i" ::= V "i" + 1 ;;
        "k" ::= V "p" % 7 - 1 ;;
        WHEN (BV.band 32 (V "p") 128 ==? 0) (
          IF (V "k" >? 1) ("m" ::= V "k") ("m" ::= 1) ;;
          CALL "calloc" [V "m", 8] ;;
          (G "h_pr" ::= G "ret_calloc" + 0 ;;
           G "h_pr$b" ::= G "ret_calloc$b" ;;
           G "h_pr$e" ::= G "ret_calloc$e") ;;
          IF (G "h_pr" ==? 0) (
            G "h_nomem" ::= 1) (
            "j" ::= 0 ;;
            WHILE (V "j" <? V "k") (
              ((G "h_q" ::= 0 ;;
                G "h_q$b" ::= 0 ;;
                G "h_q$e" ::= 0) ;;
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
                   IF (G "h_q" ==? 0) (G "h_nomem" ::= 1) ("i" ::= V "i" + V "m")))) ;;
              ("$v" ::= G "h_q" ;;
               "$a" ::= G "h_pr" + 8 * V "j" ;;
               ASSERT (G "h_pr$b" <=? G "h_pr" + 8 * V "j" &&? G "h_pr" + 8 * V "j" + 8 <=? G "h_pr$e") ;;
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
              "j" ::= V "j" + 1)))) ;;
      "u" ::= 1 ;;
      WHEN (V "i" <? G "$n") (
        ("$a" ::= G "$in" + V "i" ;;
         ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
         "u" ::= A "mem" (V "$a") + 256 * 0) ;;
        "i" ::= V "i" + 1 ;;
        "u" ::= V "u" % 4) ;;
      ((G "h_w" ::= 0 ;;
        G "h_w$b" ::= 0 ;;
        G "h_w$e" ::= 0) ;;
       WHEN (V "i" <? G "$n") (
         ("$a" ::= G "$in" + V "i" ;;
          ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
          "l" ::= A "mem" (V "$a") + 256 * 0) ;;
         "i" ::= V "i" + 1 ;;
         "l" ::= V "l" % 32 ;;
         WHEN (V "l" <? 24) (
           IF (V "l" <? G "$n" - V "i") ("m" ::= V "l") ("m" ::= G "$n" - V "i") ;;
           CALL "mk_str" [G "$in" + V "i", G "$in$b", G "$in$e", V "m"] ;;
           (G "h_w" ::= G "ret_mk_str" + 0 ;;
            G "h_w$b" ::= G "ret_mk_str$b" ;;
            G "h_w$e" ::= G "ret_mk_str$e") ;;
           IF (G "h_w" ==? 0) (G "h_nomem" ::= 1) ("i" ::= V "i" + V "m")))) ;;
      ((G "h_h" ::= 0 ;;
        G "h_h$b" ::= 0 ;;
        G "h_h$e" ::= 0) ;;
       WHEN (V "i" <? G "$n") (
         ("$a" ::= G "$in" + V "i" ;;
          ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
          "l" ::= A "mem" (V "$a") + 256 * 0) ;;
         "i" ::= V "i" + 1 ;;
         "l" ::= V "l" % 32 ;;
         WHEN (V "l" <? 24) (
           IF (V "l" <? G "$n" - V "i") ("m" ::= V "l") ("m" ::= G "$n" - V "i") ;;
           CALL "mk_str" [G "$in" + V "i", G "$in$b", G "$in$e", V "m"] ;;
           (G "h_h" ::= G "ret_mk_str" + 0 ;;
            G "h_h$b" ::= G "ret_mk_str$b" ;;
            G "h_h$e" ::= G "ret_mk_str$e") ;;
           IF (G "h_h" ==? 0) (G "h_nomem" ::= 1) ("i" ::= V "i" + V "m")))) ;;
      WHEN (G "h_nomem" ==? 0) (
        CALL "put_cal" [(G "h_c" + 0 : Expr), (G "h_c$b" : Expr), (G "h_c$e" : Expr), (G "h_d" + 0 : Expr), (G "h_d$b" : Expr), (G "h_d$e" : Expr), (G "h_pu" + 0 : Expr), (G "h_pu$b" : Expr), (G "h_pu$e" : Expr), (V "x0" : Expr), (V "x1" : Expr), (V "ty" : Expr), (V "k" : Expr), (G "h_un" + 0 : Expr), (G "h_un$b" : Expr), (G "h_un$e" : Expr), (G "h_pr" + 0 : Expr), (G "h_pr$b" : Expr), (G "h_pr$e" : Expr)] ;;
        WHEN (G "g_jmp" ==? 0) (
          CALL "put_scale" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", V "u", G "h_w" + 0, G "h_w$b", G "h_w$e", G "h_h" + 0, G "h_h$b", G "h_h$e"]) ;;
        WHEN (G "g_jmp" ==? 0) (
          ("$a" ::= G "h_d" + 8 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 8 &&? G "h_d" + 8 + 4 <=? G "h_d$e") ;;
           G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          ("$a" ::= G "h_d" + 252 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 252 &&? G "h_d" + 252 + 4 <=? G "h_d$e") ;;
           G "h_f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          ("$a" ::= G "h_d" + 216 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 216 &&? G "h_d" + 216 + 8 <=? G "h_d$e") ;;
           G "h_a" ::= A "mem" (V "$a") ;;
           G "h_a$b" ::= A "mbase" (V "$a") ;;
           G "h_a$e" ::= A "mend" (V "$a")) ;;
          (("$a" ::= G "h_d" + 224 ;;
            ASSERT (G "h_d$b" <=? G "h_d" + 224 &&? G "h_d" + 224 + 4 <=? G "h_d$e") ;;
            G "h_x0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (G "h_x0" >=? 2147483648) (G "h_x0" ::= G "h_x0" - 4294967296)) ;;
          (("$a" ::= G "h_d" + 228 ;;
            ASSERT (G "h_d$b" <=? G "h_d" + 228 &&? G "h_d" + 228 + 4 <=? G "h_d$e") ;;
            G "h_x1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (G "h_x1" >=? 2147483648) (G "h_x1" ::= G "h_x1" - 4294967296)) ;;
          ("$a" ::= G "h_d" + 248 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 248 &&? G "h_d" + 248 + 1 <=? G "h_d$e") ;;
           G "h_ty" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= G "h_d" + 249 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 249 &&? G "h_d" + 249 + 1 <=? G "h_d$e") ;;
           G "h_np" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= G "h_d" + 232 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 232 &&? G "h_d" + 232 + 8 <=? G "h_d$e") ;;
           G "h_b" ::= A "mem" (V "$a") ;;
           G "h_b$b" ::= A "mbase" (V "$a") ;;
           G "h_b$e" ::= A "mend" (V "$a")) ;;
          ("$a" ::= G "h_d" + 240 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 240 &&? G "h_d" + 240 + 8 <=? G "h_d$e") ;;
           G "h_g" ::= A "mem" (V "$a") ;;
           G "h_g$b" ::= A "mbase" (V "$a") ;;
           G "h_g$e" ::= A "mend" (V "$a")) ;;
          WHEN (G "h_g" !=? 0) (
            CALL "malloc" [8 * G "h_np" + 8] ;;
            (G "h_sv" ::= G "ret_malloc" + 0 ;;
             G "h_sv$b" ::= G "ret_malloc$b" ;;
             G "h_sv$e" ::= G "ret_malloc$e") ;;
            IF (G "h_sv" ==? 0) (
              G "h_nomem" ::= 1) (
              CALL "memcpy" [G "h_sv" + 0, G "h_sv$b", G "h_sv$e", G "h_g" + 0, G "h_g$b", G "h_g$e", 8 * G "h_np"])) ;;
          ("$a" ::= G "h_d" + 284 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 284 &&? G "h_d" + 284 + 1 <=? G "h_d$e") ;;
           G "h_u" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= G "h_d" + 288 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 288 &&? G "h_d" + 288 + 8 <=? G "h_d$e") ;;
           G "h_sw" ::= A "mem" (V "$a") ;;
           G "h_sw$b" ::= A "mbase" (V "$a") ;;
           G "h_sw$e" ::= A "mend" (V "$a")) ;;
          ("$a" ::= G "h_d" + 296 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 296 &&? G "h_d" + 296 + 8 <=? G "h_d$e") ;;
           G "h_sg" ::= A "mem" (V "$a") ;;
           G "h_sg$b" ::= A "mbase" (V "$a") ;;
           G "h_sg$e" ::= A "mend" (V "$a")) ;;
          CALL "ds_drop" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", 65535, -1] ;;
          ("$a" ::= G "h_d" + 8 ;;
           ASSERT (G "h_d$b" <=? G "h_d" + 8 &&? G "h_d" + 8 + 4 <=? G "h_d$e") ;;
           G "h_v2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          "$a" ::= G "h_d" + 252 ;;
          ASSERT (G "h_d$b" <=? G "h_d" + 252 &&? G "h_d" + 252 + 4 <=? G "h_d$e") ;;
          G "h_f2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))))))

def num_scanBody : Cmd :=
  (("$a" ::= V "stp" + 0 ;;
    ASSERT (V "stp$b" <=? V "stp" + 0 &&? V "stp" + 0 + 4 <=? V "stp$e") ;;
    "st" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "st" >=? 2147483648) ("st" ::= V "st" - 4294967296)) ;;
  ("$a" ::= V "wp" + 0 ;;
   ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
   "i" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "i" <? V "size") (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? 43) (
      "ty" ::= 4) (
      IF (V "x" ==? 45) (
        "ty" ::= 4 + 128) (
        IF (V "x" ==? 46) (
          "ty" ::= 16) (
          IF (V "x" ==? 48) (
            "ty" ::= 8) (
            IF (V "x" >=? 49 &&? V "x" <=? 57) (
              "ty" ::= 8 + 256) (
              IF (V "x" ==? 69 ||? V "x" ==? 101) ("ty" ::= 32) ("go" ::= 0)))))) ;;
    WHEN (V "go" ==? 1) (
      "k" ::= BV.band 32 (V "st") 3 + BV.band 32 (V "ty") 60 ;;
      IF (V "k" ==? 4) (
        IF (BV.band 32 (V "st") 60 !=? 0) (
          "go" ::= 0) (
          "st" ::= BV.bor 32 (V "st") (V "ty"))) (
        IF (V "k" ==? 16) (
          IF (BV.band 32 (V "st") 16 !=? 0) (
            "go" ::= 0) (
            IF (BV.band 32 (V "st") 8 !=? 0) (
              "st" ::= BV.bor 32 (V "st") (V "ty")) (
              "st" ::= BV.bor 32 (BV.bor 32 1 (V "ty")) (BV.band 32 (V "st") 448)))) (
          IF (V "k" ==? 8) (
            WHEN (BV.band 32 (V "st") 16 !=? 0) (
              "st" ::= BV.bor 32 17 (BV.band 32 (V "st") 448)) ;;
            "st" ::= BV.bor 32 (V "st") (BV.bor 32 (V "ty") 64)) (
            IF (V "k" ==? 32) (
              IF (BV.band 32 (V "st") 8 ==? 0) (
                "go" ::= 0) (
                "st" ::= BV.bor 32 2 (BV.band 32 (V "st") 448))) (
              IF (V "k" ==? 9) (
                "st" ::= BV.bor 32 (V "st") (BV.bor 32 (V "ty") 64)) (
                IF (V "k" ==? 33) (
                  IF (BV.band 32 (V "st") 8 ==? 0) (
                    "go" ::= 0) (
                    "st" ::= BV.bor 32 2 (BV.band 32 (V "st") 448))) (
                  IF (V "k" ==? 6) (
                    IF (BV.band 32 (V "st") 60 !=? 0) (
                      "go" ::= 0) (
                      "st" ::= BV.bor 32 (V "st") 4)) (
                    IF (V "k" ==? 10) ("st" ::= BV.bor 32 (V "st") 72) ("go" ::= 0)))))))) ;;
      WHEN (V "go" ==? 1) ("i" ::= V "i" + 1))) ;;
  ("$v" ::= V "st" ;;
   "$a" ::= V "stp" + 0 ;;
   ASSERT (V "stp$b" <=? V "stp" + 0 &&? V "stp" + 0 + 4 <=? V "stp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "i" ;;
   "$a" ::= V "wp" + 0 ;;
   ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  IF (BV.band 32 (V "st") 8 !=? 0) (
    G "ret_num_scan" ::= 1 ;;
    RET) (
    G "ret_num_scan" ::= 0 ;;
    RET)

def num_wholeBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("stp" ::= G "ret_alloca" + 0 ;;
    "stp$b" ::= G "ret_alloca$b" ;;
    "stp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "stp" + 0 ;;
    ASSERT (V "stp$b" <=? V "stp" + 0 &&? V "stp" + 0 + 4 <=? V "stp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "alloca" [8] ;;
   ("wp" ::= G "ret_alloca" + 0 ;;
    "wp$b" ::= G "ret_alloca$b" ;;
    "wp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "wp" + 0 ;;
    ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "num_scan" [V "s" + 0, V "s$b", V "s$e", V "size", V "stp" + 0, V "stp$b", V "stp$e", V "wp" + 0, V "wp$b", V "wp$e"] ;;
   WHEN (G "ret_num_scan" !=? 0) (
     ("$a" ::= V "wp" + 0 ;;
      ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
      "ci" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "x" ::= 1 ;;
     WHEN (V "ci" !=? V "size") (
       ("$a" ::= V "wp" + 0 ;;
        ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
        "ci" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       "$a" ::= V "s" + V "ci" ;;
       ASSERT (V "s$b" <=? V "s" + V "ci" &&? V "s" + V "ci" + 1 <=? V "s$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "x" ==? 0 ||? V "ci" ==? V "size") (
       (("$a" ::= V "stp" + 0 ;;
         ASSERT (V "stp$b" <=? V "stp" + 0 &&? V "stp" + 0 + 4 <=? V "stp$e") ;;
         "st" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "st" >=? 2147483648) ("st" ::= V "st" - 4294967296)) ;;
       G "ret_num_whole" ::= V "st" ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   G "ret_num_whole" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def put_calBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "d" ==? 0 ||? V "pur" ==? 0 ||? V "un" ==? 0 ||? V "k" >? 0 &&? V "prm" ==? 0) (
    RET) ;;
  CALL "strlen" [V "pur" + 0, V "pur$b", V "pur$e"] ;;
  "len" ::= G "ret_strlen" + 1 ;;
  WHEN (V "ty" <? 0 ||? V "ty" >? 3) (
    CALL "ck_report" [V "c" + 0, V "c$b", V "c$e", 1] ;;
    RET) ;;
  WHEN (V "k" <? 0 ||? V "k" >? 255) (
    CALL "ck_report" [V "c" + 0, V "c$b", V "c$e", 1] ;;
    RET) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "prm" + 8 * V "i" ;;
     ASSERT (V "prm$b" <=? V "prm" + 8 * V "i" &&? V "prm" + 8 * V "i" + 8 <=? V "prm$e") ;;
     "s" ::= A "mem" (V "$a") ;;
     "s$b" ::= A "mbase" (V "$a") ;;
     "s$e" ::= A "mend" (V "$a")) ;;
    "ok" ::= 0 ;;
    WHEN (V "s" !=? 0) (
      CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
      CALL "num_whole" [V "s" + 0, V "s$b", V "s$e", G "ret_strlen"] ;;
      WHEN (G "ret_num_whole" !=? 0) ("ok" ::= 1)) ;;
    WHEN (V "ok" ==? 0) (
      CALL "ck_report" [V "c" + 0, V "c$b", V "c$e", 1] ;;
      RET) ;;
    "i" ::= V "i" + 1) ;;
  CALL "m_try" [V "c" + 0, V "c$b", V "c$e", V "len"] ;;
  ("q" ::= G "ret_m_try" + 0 ;;
   "q$b" ::= G "ret_m_try$b" ;;
   "q$e" ::= G "ret_m_try$e") ;;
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
  WHEN (V "q" ==? 0) (
    CALL "ck_report" [V "c" + 0, V "c$b", V "c$e", 1] ;;
    RET) ;;
  CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "pur" + 0, V "pur$b", V "pur$e", V "len"] ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "$v" ::= BV.bor 32 (V "x") 128 ;;
   "$a" ::= V "d" + 252 ;;
   ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "x0" ;;
   "$a" ::= V "d" + 224 ;;
   ASSERT (V "d$b" <=? V "d" + 224 &&? V "d" + 224 + 4 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "x1" ;;
   "$a" ::= V "d" + 228 ;;
   ASSERT (V "d$b" <=? V "d" + 228 &&? V "d" + 228 + 4 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "ty" ;;
   "$a" ::= V "d" + 248 ;;
   ASSERT (V "d$b" <=? V "d" + 248 &&? V "d" + 248 + 1 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= V "k" ;;
   "$a" ::= V "d" + 249 ;;
   ASSERT (V "d$b" <=? V "d" + 249 &&? V "d" + 249 + 1 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("s" ::= V "un" + 0 ;;
   "s$b" ::= V "un$b" ;;
   "s$e" ::= V "un$e") ;;
  (CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
   "len" ::= G "ret_strlen" + 1 ;;
   CALL "m_try" [V "c" + 0, V "c$b", V "c$e", V "len"] ;;
   ("q" ::= G "ret_m_try" + 0 ;;
    "q$b" ::= G "ret_m_try$b" ;;
    "q$e" ::= G "ret_m_try$e") ;;
   "$v" ::= V "q" ;;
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
  WHEN (V "q" ==? 0) (
    CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "un" + 0, V "un$b", V "un$e", V "len"] ;;
  CALL "m_try" [V "c" + 0, V "c$b", V "c$e", (V "k" + 1) * 8] ;;
  ("q" ::= G "ret_m_try" + 0 ;;
   "q$b" ::= G "ret_m_try$b" ;;
   "q$e" ::= G "ret_m_try$e") ;;
  ("$v" ::= V "q" ;;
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
  WHEN (V "q" ==? 0) (
    CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  CALL "memset" [V "q" + 0, V "q$b", V "q$e", 0, (V "k" + 1) * 8] ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "prm" + 8 * V "i" ;;
     ASSERT (V "prm$b" <=? V "prm" + 8 * V "i" &&? V "prm" + 8 * V "i" + 8 <=? V "prm$e") ;;
     "s" ::= A "mem" (V "$a") ;;
     "s$b" ::= A "mbase" (V "$a") ;;
     "s$e" ::= A "mend" (V "$a")) ;;
    CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
    "len" ::= G "ret_strlen" + 1 ;;
    CALL "m_try" [V "c" + 0, V "c$b", V "c$e", V "len"] ;;
    ("r" ::= G "ret_m_try" + 0 ;;
     "r$b" ::= G "ret_m_try$b" ;;
     "r$e" ::= G "ret_m_try$e") ;;
    ("$a" ::= V "d" + 240 ;;
     ASSERT (V "d$b" <=? V "d" + 240 &&? V "d" + 240 + 8 <=? V "d$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    ("$v" ::= V "r" ;;
     "$a" ::= V "q" + 8 * V "i" ;;
     ASSERT (V "q$b" <=? V "q" + 8 * V "i" &&? V "q" + 8 * V "i" + 8 <=? V "q$e") ;;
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
    WHEN (V "r" ==? 0) (
      CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
      RET) ;;
    CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "s" + 0, V "s$b", V "s$e", V "len"] ;;
    "i" ::= V "i" + 1) ;;
  ("$a" ::= V "d" + 8 ;;
   ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "$v" ::= BV.bor 32 (V "x") 1024 ;;
  "$a" ::= V "d" + 8 ;;
  ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def put_scaleBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "d" ==? 0) RET ;;
  WHEN (V "u" !=? 1 &&? V "u" !=? 2) (
    CALL "fail" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  "lw" ::= 0 ;;
  "lh" ::= 0 ;;
  ("bad" ::= 0 ;;
   IF (V "w" ==? 0) (
     "bad" ::= 1) (
     CALL "strlen" [V "w" + 0, V "w$b", V "w$e"] ;;
     "lw" ::= G "ret_strlen" ;;
     IF (V "lw" ==? 0) (
       "bad" ::= 1) (
       ("$a" ::= V "w" + 0 ;;
        ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 1 <=? V "w$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "x" ==? 45) (
         "bad" ::= 1) (
         CALL "num_whole" [V "w" + 0, V "w$b", V "w$e", V "lw"] ;;
         WHEN (G "ret_num_whole" ==? 0) ("bad" ::= 1))))) ;;
  WHEN (V "bad" ==? 1) (
    CALL "fail" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  ("bad" ::= 0 ;;
   IF (V "h" ==? 0) (
     "bad" ::= 1) (
     CALL "strlen" [V "h" + 0, V "h$b", V "h$e"] ;;
     "lh" ::= G "ret_strlen" ;;
     IF (V "lh" ==? 0) (
       "bad" ::= 1) (
       ("$a" ::= V "h" + 0 ;;
        ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "x" ==? 45) (
         "bad" ::= 1) (
         CALL "num_whole" [V "h" + 0, V "h$b", V "h$e", V "lh"] ;;
         WHEN (G "ret_num_whole" ==? 0) ("bad" ::= 1))))) ;;
  WHEN (V "bad" ==? 1) (
    CALL "fail" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  ("$v" ::= V "u" ;;
   "$a" ::= V "d" + 284 ;;
   ASSERT (V "d$b" <=? V "d" + 284 &&? V "d" + 284 + 1 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "lw" ::= V "lw" + 1 ;;
  CALL "m_try" [V "c" + 0, V "c$b", V "c$e", V "lw"] ;;
  ("q" ::= G "ret_m_try" + 0 ;;
   "q$b" ::= G "ret_m_try$b" ;;
   "q$e" ::= G "ret_m_try$e") ;;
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
  WHEN (V "q" ==? 0) (
    CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "w" + 0, V "w$b", V "w$e", V "lw"] ;;
  "lh" ::= V "lh" + 1 ;;
  CALL "m_try" [V "c" + 0, V "c$b", V "c$e", V "lh"] ;;
  ("r" ::= G "ret_m_try" + 0 ;;
   "r$b" ::= G "ret_m_try$b" ;;
   "r$e" ::= G "ret_m_try$e") ;;
  ("$v" ::= V "r" ;;
   "$a" ::= V "d" + 296 ;;
   ASSERT (V "d$b" <=? V "d" + 296 &&? V "d" + 296 + 8 <=? V "d$e") ;;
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
  WHEN (V "r" ==? 0) (
    ("$a" ::= V "d" + 288 ;;
     ASSERT (V "d$b" <=? V "d" + 288 &&? V "d" + 288 + 8 <=? V "d$e") ;;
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
    CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "h" + 0, V "h$b", V "h$e", V "lh"] ;;
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "$v" ::= BV.bor 32 (V "x") 256 ;;
   "$a" ::= V "d" + 252 ;;
   ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "d" + 8 ;;
   ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "$v" ::= BV.bor 32 (V "x") 16384 ;;
  "$a" ::= V "d" + 8 ;;
  ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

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

def m_tryBody : Cmd :=
  WHEN (V "c" !=? 0) (
    CALL "m_base" [V "c" + 0, V "c$b", V "c$e", V "n"] ;;
    ("r" ::= G "ret_m_base" + 0 ;;
     "r$b" ::= G "ret_m_base$b" ;;
     "r$e" ::= G "ret_m_base$e") ;;
    WHEN (V "r" !=? 0) (
      (G "ret_m_try" ::= V "r" + 0 ;;
       G "ret_m_try$b" ::= V "r$b" ;;
       G "ret_m_try$e" ::= V "r$e") ;;
      RET) ;;
    CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0]) ;;
  G "ret_m_try" ::= 0 ;;
  G "ret_m_try$b" ::= 0 ;;
  G "ret_m_try$e" ::= 0

def m_freeBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "p" ==? 0) RET ;;
  ("$a" ::= V "c" + 1072 ;;
   ASSERT (V "c$b" <=? V "c" + 1072 &&? V "c" + 1072 + 8 <=? V "c$e") ;;
   "f" ::= A "mem" (V "$a") ;;
   "f$b" ::= A "mbase" (V "$a") ;;
   "f$e" ::= A "mend" (V "$a")) ;;
  IF (V "f" !=? 0) FAIL (CALL "free" [V "p" + 0, V "p$b", V "p$e"])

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

/-- Storing the calibration and the physical scale of an image description, with the decimal-number scanner of the
numbers task (`num_scan`, `num_whole`, repeated here).

* `put_cal(c, d, pur, x0, x1, ty, k, un, prm)`: nothing for a NULL
 description, purpose or units, or `k > 0` with NULL parameters; a level-1
 report for a type outside 0 .. 3, a count outside 0 .. 255, or a
 parameter that is NULL or not wholly a number; then fresh copies of the
 purpose (a level-1 report when out of memory), the ends, type and count,
 the units, a zeroed table of `k + 1` pointers and a copy of each
 parameter (warnings when out of memory); release bit 0x80 once the
 purpose is stored, valid bit 0x400 at the end.
* `put_scale(c, d, u, w, h)`: `fail` for a unit other than 1 and 2, or a
 width or height that is NULL, empty, starts with '-' or is not wholly a
 number; then the unit and fresh copies of both texts (warnings when out of
 memory, the width released when the height fails); release bit 0x100,
 valid bit 0x4000.

The harness: the context's flags and mode from bits 0 to 3 of `in[0]` (as
the suggested-palette unit); `x0 = (signed) in[1] * 1000`, `x1 = in[2] -
100`, `ty = in[3] % 6 - 1`; then from `in + 4` tokens (NULL when no byte
is left or the length byte `L` has `L % 32 >= 24`, else a fresh
0-terminated copy of the next `min(L % 32, left)` bytes): purpose, units; a
byte `p` (0 when none): `k = p % 7 - 1`, the parameters NULL when `p &
0x80`, else a zeroed table of `max(k, 1)` pointers holding the next `k`
tokens; a byte `u` (1 when none): unit `u % 4`; width and height tokens.
Calls `put_cal` then `put_scale`. Printed: the valid and release bits, the
purpose, both ends, type, count, units, the stored parameters (or "-"), the
unit, width and height (texts as length and bytes, or "-"); then, after
`ds_drop(all, -1)`, the valid and release bits. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_m_base" : GVar), ("ret_m_base$b" : GVar), ("ret_m_base$e" : GVar), ("ret_m_must" : GVar), ("ret_m_must$b" : GVar), ("ret_m_must$e" : GVar), ("ret_m_zero" : GVar), ("ret_m_zero$b" : GVar), ("ret_m_zero$e" : GVar), ("ret_m_try" : GVar), ("ret_m_try$b" : GVar), ("ret_m_try$e" : GVar), ("ret_m_arr_chk" : GVar), ("ret_m_arr_chk$b" : GVar), ("ret_m_arr_chk$e" : GVar), ("ret_m_arr" : GVar), ("ret_m_arr$b" : GVar), ("ret_m_arr$e" : GVar), ("ret_m_rearr" : GVar), ("ret_m_rearr$b" : GVar), ("ret_m_rearr$e" : GVar), ("ret_mk_desc" : GVar), ("ret_mk_desc$b" : GVar), ("ret_mk_desc$e" : GVar), ("ret_cat_cap" : GVar), ("ret_num_str" : GVar), ("ret_num_str$b" : GVar), ("ret_num_str$e" : GVar), ("g_dig" : GVar), ("g_dig$b" : GVar), ("g_dig$e" : GVar), ("g_par" : GVar), ("g_par$b" : GVar), ("g_par$e" : GVar), ("ret_mk_str" : GVar), ("ret_mk_str$b" : GVar), ("ret_mk_str$e" : GVar), ("ret_mk_stars" : GVar), ("ret_mk_stars$b" : GVar), ("ret_mk_stars$e" : GVar), ("ret_mk_ctx" : GVar), ("ret_mk_ctx$b" : GVar), ("ret_mk_ctx$e" : GVar), ("ret_mk_t8" : GVar), ("ret_mk_t8$b" : GVar), ("ret_mk_t8$e" : GVar), ("ret_mk_t16" : GVar), ("ret_mk_t16$b" : GVar), ("ret_mk_t16$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_ta" : GVar), ("h_ta$b" : GVar), ("h_ta$e" : GVar), ("h_tb" : GVar), ("h_tb$b" : GVar), ("h_tb$e" : GVar), ("h_tc" : GVar), ("h_tc$b" : GVar), ("h_tc$e" : GVar), ("h_td" : GVar), ("h_td$b" : GVar), ("h_td$e" : GVar), ("h_te" : GVar), ("h_te$b" : GVar), ("h_te$e" : GVar), ("h_tf" : GVar), ("h_tf$b" : GVar), ("h_tf$e" : GVar), ("h_sh" : GVar), ("g_jmp" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_pu" : GVar), ("h_pu$b" : GVar), ("h_pu$e" : GVar), ("h_un" : GVar), ("h_un$b" : GVar), ("h_un$e" : GVar), ("h_pr" : GVar), ("h_pr$b" : GVar), ("h_pr$e" : GVar), ("h_q" : GVar), ("h_q$b" : GVar), ("h_q$e" : GVar), ("h_w" : GVar), ("h_w$b" : GVar), ("h_w$e" : GVar), ("h_h" : GVar), ("h_h$b" : GVar), ("h_h$e" : GVar), ("h_a" : GVar), ("h_a$b" : GVar), ("h_a$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar), ("h_g" : GVar), ("h_g$b" : GVar), ("h_g$e" : GVar), ("h_sv" : GVar), ("h_sv$b" : GVar), ("h_sv$e" : GVar), ("h_sw" : GVar), ("h_sw$b" : GVar), ("h_sw$e" : GVar), ("h_sg" : GVar), ("h_sg$b" : GVar), ("h_sg$e" : GVar), ("ret_num_scan" : GVar), ("ret_num_whole" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_v" : GVar), ("h_f" : GVar), ("h_x0" : GVar), ("h_x1" : GVar), ("h_ty" : GVar), ("h_np" : GVar), ("h_u" : GVar), ("h_v2" : GVar), ("h_f2" : GVar)]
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
    (("main", proc [] [("x" : Var), ("y" : Var), ("z" : Var), ("t" : Var), ("i" : Var), ("l" : Var), ("m" : Var), ("fl" : Var), ("x0" : Var), ("x1" : Var), ("ty" : Var), ("k" : Var), ("p" : Var), ("u" : Var), ("j" : Var), ("$a" : Var), ("$v" : Var)] mainBody) : PName × Proc),
    (("num_scan", proc ["s", "s$b", "s$e", "size", "stp", "stp$b", "stp$e", "wp", "wp$b", "wp$e"] ["st", "i", "x", "ty", "go", "k", "$a", "$v"] num_scanBody) : PName × Proc),
    (("num_whole", proc ["s", "s$b", "s$e", "size"] ["stp", "stp$b", "stp$e", "wp", "wp$b", "wp$e", "ci", "x", "st", "$a", "$v", "$sp"] num_wholeBody) : PName × Proc),
    (("put_cal", proc [("c" : Var), ("c$b" : Var), ("c$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("pur" : Var), ("pur$b" : Var), ("pur$e" : Var), ("x0" : Var), ("x1" : Var), ("ty" : Var), ("k" : Var), ("un" : Var), ("un$b" : Var), ("un$e" : Var), ("prm" : Var), ("prm$b" : Var), ("prm$e" : Var)] ["s", "s$b", "s$e", "q", "q$b", "q$e", "r", "r$b", "r$e", "len", "i", "ok", "x", "$a", "$v"] put_calBody) : PName × Proc),
    (("put_scale", proc ["c", "c$b", "c$e", "d", "d$b", "d$e", "u", "w", "w$b", "w$e", "h", "h$b", "h$e"] ["q", "q$b", "q$e", "r", "r$b", "r$e", "lw", "lh", "bad", "x", "$a", "$v"] put_scaleBody) : PName × Proc),
    (("m_base", proc ["c", "c$b", "c$e", "n"] ["f", "f$b", "f$e", "$a", "$v"] m_baseBody) : PName × Proc),
    (("m_try", proc ["c", "c$b", "c$e", "n"] ["r", "r$b", "r$e", "$a", "$v"] m_tryBody) : PName × Proc),
    (("m_free", proc ["c", "c$b", "c$e", "p", "p$b", "p$e"] ["f", "f$b", "f$e", "$a", "$v"] m_freeBody) : PName × Proc),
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

end LHL.Bench.Memsafe.T7287
