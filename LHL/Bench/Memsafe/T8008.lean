/-
  memsafe benchmark `memsafe_8008`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8008Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND BSD-2-Clause AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8008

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
  CALL "galloc" [1024] ;;
  (G "g_cnt" ::= G "ret_galloc" + 0 ;;
   G "g_cnt$b" ::= G "ret_galloc$b" ;;
   G "g_cnt$e" ::= G "ret_galloc$e") ;;
  G "g_nc" ::= 0 ;;
  G "g_low" ::= 0 ;;
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "mode" ::= V "x" % 4 ;;
    IF (V "mode" ==? 1) ("e" ::= 10) (IF (V "mode" ==? 3) ("e" ::= 65) ("e" ::= 0)) ;;
    ("tab" ::= 0 ;;
     "tab$b" ::= 0 ;;
     "tab$e" ::= 0) ;;
    WHEN (V "mode" >=? 2) (
      CALL "malloc" [256] ;;
      ("tab" ::= G "ret_malloc" + 0 ;;
       "tab$b" ::= G "ret_malloc$b" ;;
       "tab$e" ::= G "ret_malloc$e") ;;
      IF (V "tab" ==? 0) (
        G "h_nomem" ::= 1) (
        "c" ::= 0 ;;
        WHILE (V "c" <? 256) (
          IF (V "c" >=? 65 &&? V "c" <=? 90) (
            "$v" ::= V "c" + 32 ;;
            "$a" ::= V "tab" + V "c" ;;
            ASSERT (V "tab$b" <=? V "tab" + V "c" &&? V "tab" + V "c" + 1 <=? V "tab$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) (
            "$v" ::= V "c" ;;
            "$a" ::= V "tab" + V "c" ;;
            ASSERT (V "tab$b" <=? V "tab" + V "c" &&? V "tab" + V "c" + 1 <=? V "tab$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
          "c" ::= V "c" + 1))) ;;
    WHEN (G "h_nomem" ==? 0) (
      "k" ::= G "$n" - 1 ;;
      CALL "malloc" [V "k" + 1] ;;
      (G "h_b" ::= G "ret_malloc" + 0 ;;
       G "h_b$b" ::= G "ret_malloc$b" ;;
       G "h_b$e" ::= G "ret_malloc$e") ;;
      IF (G "h_b" ==? 0) (
        G "h_nomem" ::= 1) (
        CALL "memcpy" [G "h_b" + 0, G "h_b$b", G "h_b$e", G "$in" + 1, G "$in$b", G "$in$e", V "k"] ;;
        ("$v" ::= V "e" ;;
         "$a" ::= G "h_b" + V "k" ;;
         ASSERT (G "h_b$b" <=? G "h_b" + V "k" &&? G "h_b" + V "k" + 1 <=? G "h_b$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        G "h_k" ::= 0 ;;
        "i" ::= 0 ;;
        WHILE (V "i" <=? V "k") (
          ("$a" ::= G "h_b" + V "i" ;;
           ASSERT (G "h_b$b" <=? G "h_b" + V "i" &&? G "h_b" + V "i" + 1 <=? G "h_b$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "x" ==? V "e") (G "h_k" ::= G "h_k" + 1) ;;
          "i" ::= V "i" + 1) ;;
        CALL "malloc" [8 * G "h_k"] ;;
        (G "h_c" ::= G "ret_malloc" + 0 ;;
         G "h_c$b" ::= G "ret_malloc$b" ;;
         G "h_c$e" ::= G "ret_malloc$e") ;;
        IF (G "h_c" ==? 0) (
          G "h_nomem" ::= 1) (
          "j" ::= 0 ;;
          "st" ::= 0 ;;
          "i" ::= 0 ;;
          WHILE (V "i" <=? V "k") (
            ("$a" ::= G "h_b" + V "i" ;;
             ASSERT (G "h_b$b" <=? G "h_b" + V "i" &&? G "h_b" + V "i" + 1 <=? G "h_b$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "x" ==? V "e") (
              ("q" ::= G "h_b" + V "st" ;;
               "q$b" ::= G "h_b$b" ;;
               "q$e" ::= G "h_b$e") ;;
              ("$v" ::= V "q" ;;
               "$a" ::= G "h_c" + 8 * V "j" ;;
               ASSERT (G "h_c$b" <=? G "h_c" + 8 * V "j" &&? G "h_c" + 8 * V "j" + 8 <=? G "h_c$e") ;;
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
              "j" ::= V "j" + 1 ;;
              "st" ::= V "i" + 1) ;;
            "i" ::= V "i" + 1) ;;
          CALL "radix_order" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_k", V "tab" + 0, V "tab$b", V "tab$e", V "e"] ;;
          G "h_r" ::= G "ret_radix_order"))))

def radix_orderBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [256] ;;
   ("tr0" ::= G "ret_alloca" + 0 ;;
    "tr0$b" ::= G "ret_alloca$b" ;;
    "tr0$e" ::= G "ret_alloca$e") ;;
   IF (V "tab" ==? 0) (
     ("tr" ::= V "tr0" + 0 ;;
      "tr$b" ::= V "tr0$b" ;;
      "tr$e" ::= V "tr0$e") ;;
     "c" ::= 0 ;;
     WHILE (V "c" <? V "e") (
       ("$v" ::= BV.add 32 (V "c") 1 ;;
        "$a" ::= V "tr0" + V "c" ;;
        ASSERT (V "tr0$b" <=? V "tr0" + V "c" &&? V "tr0" + V "c" + 1 <=? V "tr0$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "c" ::= BV.add 32 (V "c") 1) ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "tr0" + V "c" ;;
      ASSERT (V "tr0$b" <=? V "tr0" + V "c" &&? V "tr0" + V "c" + 1 <=? V "tr0$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "c" ::= BV.add 32 (V "c") 1 ;;
     WHILE (V "c" <? 256) (
       ("$v" ::= V "c" ;;
        "$a" ::= V "tr0" + V "c" ;;
        ASSERT (V "tr0$b" <=? V "tr0" + V "c" &&? V "tr0" + V "c" + 1 <=? V "tr0$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "c" ::= BV.add 32 (V "c") 1) ;;
     "e" ::= 0) (
     ("$a" ::= V "tab" + V "e" ;;
      ASSERT (V "tab$b" <=? V "tab" + V "e" &&? V "tab" + V "e" + 1 <=? V "tab$e") ;;
      "e" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("tr" ::= V "tab" + 0 ;;
      "tr$b" ::= V "tab$b" ;;
      "tr$e" ::= V "tab$e") ;;
     WHEN (V "e" !=? 0 &&? V "e" !=? 255) (
       G "last_err" ::= 22 ;;
       G "ret_radix_order" ::= -1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   CALL "radix_pass" [V "a" + 0, V "a$b", V "a$e", V "n", 0, V "tr" + 0, V "tr$b", V "tr$e", V "e"] ;;
   G "ret_radix_order" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def radix_passBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8192] ;;
   ("s" ::= G "ret_alloca" + 0 ;;
    "s$b" ::= G "ret_alloca$b" ;;
    "s$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [2048] ;;
   ("top" ::= G "ret_alloca" + 0 ;;
    "top$b" ::= G "ret_alloca$b" ;;
    "top$e" ::= G "ret_alloca$e") ;;
   ("sp" ::= V "s" + 0 ;;
    "sp$b" ::= V "s$b" ;;
    "sp$e" ::= V "s$e") ;;
   (("$v" ::= V "a" ;;
     "$a" ::= V "sp" + 0 ;;
     ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 8 <=? V "sp$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "a$b" ;;
     "mend"⟦V "$a"⟧ ::= V "a$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= V "n" ;;
     "$a" ::= V "sp" + 8 ;;
     ASSERT (V "sp$b" <=? V "sp" + 8 &&? V "sp" + 8 + 4 <=? V "sp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= V "i" ;;
     "$a" ::= V "sp" + 12 ;;
     ASSERT (V "sp$b" <=? V "sp" + 12 &&? V "sp" + 12 + 4 <=? V "sp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "sp" ::= V "sp" + 16 ;;
    "sp$b" ::= V "sp$b" ;;
    "sp$e" ::= V "sp$e") ;;
   WHILE (V "s" <? V "sp") (
     (("sp" ::= V "sp" + -16 ;;
       "sp$b" ::= V "sp$b" ;;
       "sp$e" ::= V "sp$e") ;;
      ("$a" ::= V "sp" + 0 ;;
       ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 8 <=? V "sp$e") ;;
       "a" ::= A "mem" (V "$a") ;;
       "a$b" ::= A "mbase" (V "$a") ;;
       "a$e" ::= A "mend" (V "$a")) ;;
      (("$a" ::= V "sp" + 8 ;;
        ASSERT (V "sp$b" <=? V "sp" + 8 &&? V "sp" + 8 + 4 <=? V "sp$e") ;;
        "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296)) ;;
      ("$a" ::= V "sp" + 12 ;;
       ASSERT (V "sp$b" <=? V "sp" + 12 &&? V "sp" + 12 + 4 <=? V "sp$e") ;;
       "i" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "i" >=? 2147483648) ("i" ::= V "i" - 4294967296)) ;;
     IF (V "n" <? 20) (
       CALL "insert_order" [V "a" + 0, V "a$b", V "a$e", V "n", V "i", V "tr" + 0, V "tr$b", V "tr$e", V "e"]) (
       ("an" ::= V "a" + 8 * V "n" ;;
        "an$b" ::= V "a$b" ;;
        "an$e" ::= V "a$e") ;;
       "go" ::= 1 ;;
       WHEN (G "g_nc" ==? 0) (
         G "g_low" ::= 255 ;;
         ("ak" ::= V "a" + 0 ;;
          "ak$b" ::= V "a$b" ;;
          "ak$e" ::= V "a$e") ;;
         WHILE (V "ak" <? V "an") (
           ("$a" ::= V "ak" + 0 ;;
            ASSERT (V "ak$b" <=? V "ak" + 0 &&? V "ak" + 0 + 8 <=? V "ak$e") ;;
            "r" ::= A "mem" (V "$a") ;;
            "r$b" ::= A "mbase" (V "$a") ;;
            "r$e" ::= A "mend" (V "$a")) ;;
           ("ak" ::= V "ak" + 8 ;;
            "ak$b" ::= V "ak$b" ;;
            "ak$e" ::= V "ak$e") ;;
           ("$a" ::= V "r" + V "i" ;;
            ASSERT (V "r$b" <=? V "r" + V "i" &&? V "r" + V "i" + 1 <=? V "r$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           ("$a" ::= V "tr" + V "x" ;;
            ASSERT (V "tr$b" <=? V "tr" + V "x" &&? V "tr" + V "x" + 1 <=? V "tr$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           ("$a" ::= G "g_cnt" + 4 * V "c" ;;
            ASSERT (G "g_cnt$b" <=? G "g_cnt" + 4 * V "c" &&? G "g_cnt" + 4 * V "c" + 4 <=? G "g_cnt$e") ;;
            "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           "y" ::= BV.add 32 (V "y") 1 ;;
           ("$v" ::= V "y" ;;
            "$a" ::= G "g_cnt" + 4 * V "c" ;;
            ASSERT (G "g_cnt$b" <=? G "g_cnt" + 4 * V "c" &&? G "g_cnt" + 4 * V "c" + 4 <=? G "g_cnt$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP) ;;
           WHEN (V "y" ==? 1 &&? V "c" !=? V "e") (
             WHEN (V "c" <? G "g_low") (G "g_low" ::= V "c") ;;
             G "g_nc" ::= BV.add 32 (G "g_nc") 1)) ;;
         WHEN (V "s" + 8192 <? V "sp" + 16 * G "g_nc") (
           CALL "radix_pass" [V "a" + 0, V "a$b", V "a$e", V "n", V "i", V "tr" + 0, V "tr$b", V "tr$e", V "e"] ;;
           "go" ::= 0)) ;;
       WHEN (V "go" ==? 1) (
         "ok" ::= 0 ;;
         WHEN (G "g_nc" ==? 1) (
           ("$a" ::= G "g_cnt" + 4 * G "g_low" ;;
            ASSERT (G "g_cnt$b" <=? G "g_cnt" + 4 * G "g_low" &&? G "g_cnt" + 4 * G "g_low" + 4 <=? G "g_cnt$e") ;;
            "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (V "y" ==? BV.cast 32 (V "n")) ("ok" ::= 1)) ;;
         IF (V "ok" ==? 1) (
           (("$v" ::= V "a" ;;
             "$a" ::= V "sp" + 0 ;;
             ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 8 <=? V "sp$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "a$b" ;;
             "mend"⟦V "$a"⟧ ::= V "a$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
            ("$v" ::= V "n" ;;
             "$a" ::= V "sp" + 8 ;;
             ASSERT (V "sp$b" <=? V "sp" + 8 &&? V "sp" + 8 + 4 <=? V "sp$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$v" ::= V "i" + 1 ;;
             "$a" ::= V "sp" + 12 ;;
             ASSERT (V "sp$b" <=? V "sp" + 12 &&? V "sp" + 12 + 4 <=? V "sp$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            "sp" ::= V "sp" + 16 ;;
            "sp$b" ::= V "sp$b" ;;
            "sp$e" ::= V "sp$e") ;;
           G "g_nc" ::= 0 ;;
           "$v" ::= 0 ;;
           "$a" ::= G "g_cnt" + 4 * G "g_low" ;;
           ASSERT (G "g_cnt$b" <=? G "g_cnt" + 4 * G "g_low" &&? G "g_cnt" + 4 * G "g_low" + 4 <=? G "g_cnt$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) (
           ("sp0" ::= V "sp" + 0 ;;
            "sp0$b" ::= V "sp$b" ;;
            "sp0$e" ::= V "sp$e") ;;
           ("sp1" ::= V "sp" + 0 ;;
            "sp1$b" ::= V "sp$b" ;;
            "sp1$e" ::= V "sp$e") ;;
           "bc" ::= 2 ;;
           IF (V "e" ==? 0) (
             ("$a" ::= G "g_cnt" + 0 ;;
              ASSERT (G "g_cnt$b" <=? G "g_cnt" + 0 &&? G "g_cnt" + 0 + 4 <=? G "g_cnt$e") ;;
              "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             ("ak" ::= V "a" + 8 * V "y" ;;
              "ak$b" ::= V "a$b" ;;
              "ak$e" ::= V "a$e") ;;
             "$v" ::= V "ak" ;;
             "$a" ::= V "top" + 0 ;;
             ASSERT (V "top$b" <=? V "top" + 0 &&? V "top" + 0 + 8 <=? V "top$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "ak$b" ;;
             "mend"⟦V "$a"⟧ ::= V "ak$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) (
             ("ak" ::= V "a" + 0 ;;
              "ak$b" ::= V "a$b" ;;
              "ak$e" ::= V "a$e") ;;
             "$v" ::= V "an" ;;
             "$a" ::= V "top" + 8 * 255 ;;
             ASSERT (V "top$b" <=? V "top" + 8 * 255 &&? V "top" + 8 * 255 + 8 <=? V "top$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "an$b" ;;
             "mend"⟦V "$a"⟧ ::= V "an$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
           ("cp" ::= G "g_cnt" + 4 * G "g_low" ;;
            "cp$b" ::= G "g_cnt$b" ;;
            "cp$e" ::= G "g_cnt$e") ;;
           WHILE (G "g_nc" >? 0) (
             ("$a" ::= V "cp" + 0 ;;
              ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
              "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHILE (V "y" ==? 0) (
               ("cp" ::= V "cp" + 4 ;;
                "cp$b" ::= V "cp$b" ;;
                "cp$e" ::= V "cp$e") ;;
               "$a" ::= V "cp" + 0 ;;
               ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
               "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             ("$a" ::= V "cp" + 0 ;;
              ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
              "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHEN (V "y" >? 1) (
               ("$a" ::= V "cp" + 0 ;;
                ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
                "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               WHEN (V "bc" <? V "y") (
                 ("$a" ::= V "cp" + 0 ;;
                  ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
                  "bc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                 "sp1" ::= V "sp" + 0 ;;
                 "sp1$b" ::= V "sp$b" ;;
                 "sp1$e" ::= V "sp$e") ;;
               ("$a" ::= V "cp" + 0 ;;
                ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
                "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               ("$v" ::= V "ak" ;;
                "$a" ::= V "sp" + 0 ;;
                ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 8 <=? V "sp$e") ;;
                "mbase"⟦V "$a"⟧ ::= V "ak$b" ;;
                "mend"⟦V "$a"⟧ ::= V "ak$e" ;;
                "mem"⟦V "$a"⟧ ::= V "$v" ;;
                "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                SKIP) ;;
               ("$v" ::= V "y" ;;
                "$a" ::= V "sp" + 8 ;;
                ASSERT (V "sp$b" <=? V "sp" + 8 &&? V "sp" + 8 + 4 <=? V "sp$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                SKIP) ;;
               ("$v" ::= V "i" + 1 ;;
                "$a" ::= V "sp" + 12 ;;
                ASSERT (V "sp$b" <=? V "sp" + 12 &&? V "sp" + 12 + 4 <=? V "sp$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                SKIP) ;;
               "sp" ::= V "sp" + 16 ;;
               "sp$b" ::= V "sp$b" ;;
               "sp$e" ::= V "sp$e") ;;
             ("$a" ::= V "cp" + 0 ;;
              ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
              "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             ("ak" ::= V "ak" + 8 * V "y" ;;
              "ak$b" ::= V "ak$b" ;;
              "ak$e" ::= V "ak$e") ;;
             ("$v" ::= V "ak" ;;
              "$a" ::= V "top" + 8 * ((V "cp" - G "g_cnt") / 4) ;;
              ASSERT (V "top$b" <=? V "top" + 8 * ((V "cp" - G "g_cnt") / 4) &&? V "top" + 8 * ((V "cp" - G "g_cnt") / 4) + 8 <=? V "top$e") ;;
              "mbase"⟦V "$a"⟧ ::= V "ak$b" ;;
              "mend"⟦V "$a"⟧ ::= V "ak$e" ;;
              "mem"⟦V "$a"⟧ ::= V "$v" ;;
              "mem"⟦V "$a" + 1⟧ ::= 0 ;;
              "mem"⟦V "$a" + 2⟧ ::= 0 ;;
              "mem"⟦V "$a" + 3⟧ ::= 0 ;;
              "mem"⟦V "$a" + 4⟧ ::= 0 ;;
              "mem"⟦V "$a" + 5⟧ ::= 0 ;;
              "mem"⟦V "$a" + 6⟧ ::= 0 ;;
              "mem"⟦V "$a" + 7⟧ ::= 0 ;;
              SKIP) ;;
             G "g_nc" ::= BV.sub 32 (G "g_nc") 1 ;;
             "cp" ::= V "cp" + 4 ;;
             "cp$b" ::= V "cp$b" ;;
             "cp$e" ::= V "cp$e") ;;
           (("$a" ::= V "sp0" + 0 ;;
             ASSERT (V "sp0$b" <=? V "sp0" + 0 &&? V "sp0" + 0 + 8 <=? V "sp0$e") ;;
             "tp" ::= A "mem" (V "$a") ;;
             "tp$b" ::= A "mbase" (V "$a") ;;
             "tp$e" ::= A "mend" (V "$a")) ;;
            (("$a" ::= V "sp0" + 8 ;;
              ASSERT (V "sp0$b" <=? V "sp0" + 8 &&? V "sp0" + 8 + 4 <=? V "sp0$e") ;;
              "tn" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHEN (V "tn" >=? 2147483648) ("tn" ::= V "tn" - 4294967296)) ;;
            (("$a" ::= V "sp0" + 12 ;;
              ASSERT (V "sp0$b" <=? V "sp0" + 12 &&? V "sp0" + 12 + 4 <=? V "sp0$e") ;;
              "ti" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHEN (V "ti" >=? 2147483648) ("ti" ::= V "ti" - 4294967296)) ;;
            ("$a" ::= V "sp1" + 0 ;;
             ASSERT (V "sp1$b" <=? V "sp1" + 0 &&? V "sp1" + 0 + 8 <=? V "sp1$e") ;;
             "q" ::= A "mem" (V "$a") ;;
             "q$b" ::= A "mbase" (V "$a") ;;
             "q$e" ::= A "mend" (V "$a")) ;;
            ("$v" ::= V "q" ;;
             "$a" ::= V "sp0" + 0 ;;
             ASSERT (V "sp0$b" <=? V "sp0" + 0 &&? V "sp0" + 0 + 8 <=? V "sp0$e") ;;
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
            (("$a" ::= V "sp1" + 8 ;;
              ASSERT (V "sp1$b" <=? V "sp1" + 8 &&? V "sp1" + 8 + 4 <=? V "sp1$e") ;;
              "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
            ("$v" ::= V "x" ;;
             "$a" ::= V "sp0" + 8 ;;
             ASSERT (V "sp0$b" <=? V "sp0" + 8 &&? V "sp0" + 8 + 4 <=? V "sp0$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            (("$a" ::= V "sp1" + 12 ;;
              ASSERT (V "sp1$b" <=? V "sp1" + 12 &&? V "sp1" + 12 + 4 <=? V "sp1$e") ;;
              "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
            ("$v" ::= V "x" ;;
             "$a" ::= V "sp0" + 12 ;;
             ASSERT (V "sp0$b" <=? V "sp0" + 12 &&? V "sp0" + 12 + 4 <=? V "sp0$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$v" ::= V "tp" ;;
             "$a" ::= V "sp1" + 0 ;;
             ASSERT (V "sp1$b" <=? V "sp1" + 0 &&? V "sp1" + 0 + 8 <=? V "sp1$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "tp$b" ;;
             "mend"⟦V "$a"⟧ ::= V "tp$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
            ("$v" ::= V "tn" ;;
             "$a" ::= V "sp1" + 8 ;;
             ASSERT (V "sp1$b" <=? V "sp1" + 8 &&? V "sp1" + 8 + 4 <=? V "sp1$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            "$v" ::= V "ti" ;;
            "$a" ::= V "sp1" + 12 ;;
            ASSERT (V "sp1$b" <=? V "sp1" + 12 &&? V "sp1" + 12 + 4 <=? V "sp1$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP) ;;
           ("aj" ::= V "a" + 0 ;;
            "aj$b" ::= V "a$b" ;;
            "aj$e" ::= V "a$e") ;;
           WHILE (V "aj" <? V "an") (
             ("$a" ::= V "aj" + 0 ;;
              ASSERT (V "aj$b" <=? V "aj" + 0 &&? V "aj" + 0 + 8 <=? V "aj$e") ;;
              "r" ::= A "mem" (V "$a") ;;
              "r$b" ::= A "mbase" (V "$a") ;;
              "r$e" ::= A "mend" (V "$a")) ;;
             "in" ::= 1 ;;
             WHILE (V "in" ==? 1) (
               ("$a" ::= V "r" + V "i" ;;
                ASSERT (V "r$b" <=? V "r" + V "i" &&? V "r" + V "i" + 1 <=? V "r$e") ;;
                "x" ::= A "mem" (V "$a") + 256 * 0) ;;
               ("$a" ::= V "tr" + V "x" ;;
                ASSERT (V "tr$b" <=? V "tr" + V "x" &&? V "tr" + V "x" + 1 <=? V "tr$e") ;;
                "c" ::= A "mem" (V "$a") + 256 * 0) ;;
               ("$a" ::= V "top" + 8 * V "c" ;;
                ASSERT (V "top$b" <=? V "top" + 8 * V "c" &&? V "top" + 8 * V "c" + 8 <=? V "top$e") ;;
                "ak" ::= A "mem" (V "$a") ;;
                "ak$b" ::= A "mbase" (V "$a") ;;
                "ak$e" ::= A "mend" (V "$a")) ;;
               ("ak" ::= V "ak" + -8 ;;
                "ak$b" ::= V "ak$b" ;;
                "ak$e" ::= V "ak$e") ;;
               ("$v" ::= V "ak" ;;
                "$a" ::= V "top" + 8 * V "c" ;;
                ASSERT (V "top$b" <=? V "top" + 8 * V "c" &&? V "top" + 8 * V "c" + 8 <=? V "top$e") ;;
                "mbase"⟦V "$a"⟧ ::= V "ak$b" ;;
                "mend"⟦V "$a"⟧ ::= V "ak$e" ;;
                "mem"⟦V "$a"⟧ ::= V "$v" ;;
                "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                SKIP) ;;
               IF (V "aj" <? V "ak") (
                 ("$a" ::= V "ak" + 0 ;;
                  ASSERT (V "ak$b" <=? V "ak" + 0 &&? V "ak" + 0 + 8 <=? V "ak$e") ;;
                  "t" ::= A "mem" (V "$a") ;;
                  "t$b" ::= A "mbase" (V "$a") ;;
                  "t$e" ::= A "mend" (V "$a")) ;;
                 ("$v" ::= V "r" ;;
                  "$a" ::= V "ak" + 0 ;;
                  ASSERT (V "ak$b" <=? V "ak" + 0 &&? V "ak" + 0 + 8 <=? V "ak$e") ;;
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
                 "r" ::= V "t" + 0 ;;
                 "r$b" ::= V "t$b" ;;
                 "r$e" ::= V "t$e") (
                 "in" ::= 0)) ;;
             ("$v" ::= V "r" ;;
              "$a" ::= V "aj" + 0 ;;
              ASSERT (V "aj$b" <=? V "aj" + 0 &&? V "aj" + 0 + 8 <=? V "aj$e") ;;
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
             ("$a" ::= G "g_cnt" + 4 * V "c" ;;
              ASSERT (G "g_cnt$b" <=? G "g_cnt" + 4 * V "c" &&? G "g_cnt" + 4 * V "c" + 4 <=? G "g_cnt$e") ;;
              "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             ("aj" ::= V "aj" + 8 * V "y" ;;
              "aj$b" ::= V "aj$b" ;;
              "aj$e" ::= V "aj$e") ;;
             "$v" ::= 0 ;;
             "$a" ::= G "g_cnt" + 4 * V "c" ;;
             ASSERT (G "g_cnt$b" <=? G "g_cnt" + 4 * V "c" &&? G "g_cnt" + 4 * V "c" + 4 <=? G "g_cnt$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP)))))) ;;
  G "stk_top" ::= V "$sp"

def insert_orderBody : Cmd :=
  ("ak" ::= V "a" + 8 ;;
   "ak$b" ::= V "a$b" ;;
   "ak$e" ::= V "a$e") ;;
  "n" ::= V "n" - 1 ;;
  WHILE (V "n" >=? 1) (
    ("ai" ::= V "ak" + 0 ;;
     "ai$b" ::= V "ak$b" ;;
     "ai$e" ::= V "ak$e") ;;
    "go1" ::= 1 ;;
    WHILE (V "go1" ==? 1 &&? V "a" <? V "ai") (
      ("$a" ::= V "ai" + 0 ;;
       ASSERT (V "ai$b" <=? V "ai" + 0 &&? V "ai" + 0 + 8 <=? V "ai$e") ;;
       "s" ::= A "mem" (V "$a") ;;
       "s$b" ::= A "mbase" (V "$a") ;;
       "s$e" ::= A "mend" (V "$a")) ;;
      ("s" ::= V "s" + V "b" ;;
       "s$b" ::= V "s$b" ;;
       "s$e" ::= V "s$e") ;;
      ("$a" ::= V "ai" + -8 ;;
       ASSERT (V "ai$b" <=? V "ai" + -8 &&? V "ai" + -8 + 8 <=? V "ai$e") ;;
       "t" ::= A "mem" (V "$a") ;;
       "t$b" ::= A "mbase" (V "$a") ;;
       "t$e" ::= A "mend" (V "$a")) ;;
      ("t" ::= V "t" + V "b" ;;
       "t$b" ::= V "t$b" ;;
       "t$e" ::= V "t$e") ;;
      "go2" ::= 1 ;;
      WHILE (V "go2" ==? 1) (
        ("$a" ::= V "s" + 0 ;;
         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "tr" + V "x" ;;
         ASSERT (V "tr$b" <=? V "tr" + V "x" &&? V "tr" + V "x" + 1 <=? V "tr$e") ;;
         "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "ch" ==? V "e") (
          "go2" ::= 0) (
          ("$a" ::= V "t" + 0 ;;
           ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 1 <=? V "t$e") ;;
           "y" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "tr" + V "y" ;;
           ASSERT (V "tr$b" <=? V "tr" + V "y" &&? V "tr" + V "y" + 1 <=? V "tr$e") ;;
           "y" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "ch" !=? V "y") (
            "go2" ::= 0) (
            ("s" ::= V "s" + 1 ;;
             "s$b" ::= V "s$b" ;;
             "s$e" ::= V "s$e") ;;
            "t" ::= V "t" + 1 ;;
            "t$b" ::= V "t$b" ;;
            "t$e" ::= V "t$e"))) ;;
      ("$a" ::= V "t" + 0 ;;
       ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 1 <=? V "t$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= V "tr" + V "y" ;;
       ASSERT (V "tr$b" <=? V "tr" + V "y" &&? V "tr" + V "y" + 1 <=? V "tr$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "y" <=? V "ch") (
        "go1" ::= 0) (
        ("$a" ::= V "ai" + 0 ;;
         ASSERT (V "ai$b" <=? V "ai" + 0 &&? V "ai" + 0 + 8 <=? V "ai$e") ;;
         "s" ::= A "mem" (V "$a") ;;
         "s$b" ::= A "mbase" (V "$a") ;;
         "s$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "ai" + -8 ;;
         ASSERT (V "ai$b" <=? V "ai" + -8 &&? V "ai" + -8 + 8 <=? V "ai$e") ;;
         "q" ::= A "mem" (V "$a") ;;
         "q$b" ::= A "mbase" (V "$a") ;;
         "q$e" ::= A "mend" (V "$a")) ;;
        ("$v" ::= V "q" ;;
         "$a" ::= V "ai" + 0 ;;
         ASSERT (V "ai$b" <=? V "ai" + 0 &&? V "ai" + 0 + 8 <=? V "ai$e") ;;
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
        ("$v" ::= V "s" ;;
         "$a" ::= V "ai" + -8 ;;
         ASSERT (V "ai$b" <=? V "ai" + -8 &&? V "ai" + -8 + 8 <=? V "ai$e") ;;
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
        "ai" ::= V "ai" + -8 ;;
        "ai$b" ::= V "ai$b" ;;
        "ai$e" ::= V "ai$e")) ;;
    ("ak" ::= V "ak" + 8 ;;
     "ak$b" ::= V "ak$b" ;;
     "ak$e" ::= V "ak$e") ;;
    "n" ::= V "n" - 1)

/-- Sorting an array of byte strings by their bytes (`radix_order`). The harness: a mode
`in[0] % 4` choosing no table (end byte 0, or a newline) or a case-folding
table (end byte 0, or an upper-case `A` the table does not map to an end
value); the strings are a copy of the rest of the input with the end byte
appended, cut after each end byte, and an array of exactly as many pointers
to their starts; then one call. The passes' static bin counts are a zeroed
global object. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_radix_order" : GVar), ("g_cnt" : GVar), ("g_cnt$b" : GVar), ("g_cnt$e" : GVar), ("g_nc" : GVar), ("g_low" : GVar), ("ret_digit_char" : GVar), ("ret_hex_char" : GVar), ("ret_upper_char" : GVar), ("ret_graph_char" : GVar), ("ret_ascii_char" : GVar), ("ret_lower_of" : GVar), ("ret_text_order" : GVar), ("ret_text_order_n" : GVar), ("last_err" : GVar), ("ret_seek_char" : GVar), ("ret_seek_char$b" : GVar), ("ret_seek_char$e" : GVar), ("ret_grow_array" : GVar), ("ret_grow_array$b" : GVar), ("ret_grow_array$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("ret_star_buf" : GVar), ("ret_star_buf$b" : GVar), ("ret_star_buf$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("h_k" : GVar), ("h_a" : GVar), ("h_x" : GVar)]
  arrays := [("mem", G "mem_cap" + G "stk_cap"), ("mbase", G "mem_cap" + G "stk_cap"), ("mend", G "mem_cap" + G "stk_cap")]
  procs := [
    ("malloc", proc ["sz"] ["$a", "$v"] mallocBody),
    ("alloca", proc ["sz"] ["$a", "$v"] allocaBody),
    ("galloc", proc ["sz"] ["i", "$a", "$v"] gallocBody),
    ("calloc", proc ["n", "m"] ["sz", "i", "$a", "$v"] callocBody),
    ("free", proc ["p", "p$b", "p$e"] ["$a", "$v"] freeBody),
    ("realloc", proc ["p", "p$b", "p$e", "sz"] ["i", "k", "$a", "$v"] reallocBody),
    ("memcpy", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memcpyBody),
    ("memmove", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memmoveBody),
    ("memset", proc ["d", "d$b", "d$e", "c", "n"] ["i", "$a", "$v"] memsetBody),
    ("memcmp", proc ["a", "a$b", "a$e", "b", "b$b", "b$e", "n"] ["i", "r", "$a", "$v"] memcmpBody),
    ("strlen", proc ["s", "s$b", "s$e"] ["i", "c", "$a", "$v"] strlenBody),
    ("memchr", proc ["s", "s$b", "s$e", "c", "n"] ["i", "x", "go", "$a", "$v"] memchrBody),
    ("main", proc [] ["tab", "tab$b", "tab$e", "q", "q$b", "q$e", "x", "mode", "e", "c", "k", "i", "j", "st", "$a", "$v"] mainBody),
    ("radix_order", proc ["a", "a$b", "a$e", "n", "tab", "tab$b", "tab$e", "e"] ["tr", "tr$b", "tr$e", "tr0", "tr0$b", "tr0$e", "c", "$a", "$v", "$sp"] radix_orderBody),
    ("radix_pass", proc ["a", "a$b", "a$e", "n", "i", "tr", "tr$b", "tr$e", "e"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("sp" : Var), ("sp$b" : Var), ("sp$e" : Var), ("sp0" : Var), ("sp0$b" : Var), ("sp0$e" : Var), ("sp1" : Var), ("sp1$b" : Var), ("sp1$e" : Var), ("ak" : Var), ("ak$b" : Var), ("ak$e" : Var), ("an" : Var), ("an$b" : Var), ("an$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("aj" : Var), ("aj$b" : Var), ("aj$e" : Var), ("top" : Var), ("top$b" : Var), ("top$e" : Var), ("cp" : Var), ("cp$b" : Var), ("cp$e" : Var), ("tp" : Var), ("tp$b" : Var), ("tp$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("c" : Var), ("x" : Var), ("y" : Var), ("bc" : Var), ("tn" : Var), ("ti" : Var), ("go" : Var), ("ok" : Var), ("in" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] radix_passBody),
    ("insert_order", proc ["a", "a$b", "a$e", "n", "b", "tr", "tr$b", "tr$e", "e"] [("ak" : Var), ("ak$b" : Var), ("ak$e" : Var), ("ai" : Var), ("ai$b" : Var), ("ai$e" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("ch" : Var), ("x" : Var), ("y" : Var), ("go1" : Var), ("go2" : Var), ("$a" : Var), ("$v" : Var)] insert_orderBody)]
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

end LHL.Bench.Memsafe.T8008
