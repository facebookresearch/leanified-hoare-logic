/-
  memsafe benchmark `memsafe_7891`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7891Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND BSD-2-Clause AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7891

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
    G "g_size" ::= V "x" % 9 ;;
    "k" ::= G "$n" - 1 ;;
    IF (G "g_size" !=? 0) (G "h_k" ::= V "k" / G "g_size") (G "h_k" ::= V "k" % 4) ;;
    CALL "malloc" [G "h_k" * G "g_size"] ;;
    (G "h_d" ::= G "ret_malloc" + 0 ;;
     G "h_d$b" ::= G "ret_malloc$b" ;;
     G "h_d$e" ::= G "ret_malloc$e") ;;
    IF (G "h_d" ==? 0) (
      G "h_nomem" ::= 1) (
      CALL "memcpy" [G "h_d" + 0, G "h_d$b", G "h_d$e", G "$in" + 1, G "$in$b", G "$in$e", G "h_k" * G "g_size"] ;;
      CALL "heap_order" [G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_k", G "g_size"] ;;
      G "h_r" ::= G "ret_heap_order"))

def heap_orderBody : Cmd :=
  WHEN (V "nm" <=? 1) (
    G "ret_heap_order" ::= 0 ;;
    RET) ;;
  WHEN (V "sz" ==? 0) (
    G "last_err" ::= 22 ;;
    G "ret_heap_order" ::= -1 ;;
    RET) ;;
  CALL "malloc" [V "sz"] ;;
  ("k" ::= G "ret_malloc" + 0 ;;
   "k$b" ::= G "ret_malloc$b" ;;
   "k$e" ::= G "ret_malloc$e") ;;
  WHEN (V "k" ==? 0) (
    G "ret_heap_order" ::= -1 ;;
    RET) ;;
  ("base" ::= V "v" + -V "sz" ;;
   "base$b" ::= V "v$b" ;;
   "base$e" ::= V "v$e") ;;
  "l" ::= BV.add 64 (BV.udiv 64 (V "nm") 2) 1 ;;
  "l" ::= BV.sub 64 (V "l") 1 ;;
  WHILE (V "l" !=? 0) (
    "i" ::= V "l" ;;
    ("fl" ::= 1 ;;
     "j" ::= BV.mul 64 (V "i") 2 ;;
     WHILE (V "fl" ==? 1 &&? V "j" <=? V "nm") (
       (("p" ::= V "base" + BV.mul 64 (V "j") (V "sz") ;;
         "p$b" ::= V "base$b" ;;
         "p$e" ::= V "base$e") ;;
        WHEN (V "j" <? V "nm") (
          CALL "order_items" [V "p" + 0, V "p$b", V "p$e", V "p" + V "sz", V "p$b", V "p$e"] ;;
          WHEN (G "ret_order_items" <? 0) (
            ("p" ::= V "p" + V "sz" ;;
             "p$b" ::= V "p$b" ;;
             "p$e" ::= V "p$e") ;;
            "j" ::= BV.add 64 (V "j") 1))) ;;
       ("t" ::= V "base" + BV.mul 64 (V "i") (V "sz") ;;
        "t$b" ::= V "base$b" ;;
        "t$e" ::= V "base$e") ;;
       CALL "order_items" [V "p" + 0, V "p$b", V "p$e", V "t" + 0, V "t$b", V "t$e"] ;;
       IF (G "ret_order_items" <=? 0) (
         "fl" ::= 0) (
         ("cnt" ::= V "sz" ;;
          "go" ::= 1 ;;
          WHILE (V "go" ==? 1) (
            ("$a" ::= V "t" + 0 ;;
             ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 1 <=? V "t$e") ;;
             "tmp" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$a" ::= V "p" + 0 ;;
             ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$v" ::= V "x" ;;
             "$a" ::= V "t" + 0 ;;
             ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 1 <=? V "t$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("t" ::= V "t" + 1 ;;
             "t$b" ::= V "t$b" ;;
             "t$e" ::= V "t$e") ;;
            ("$v" ::= V "tmp" ;;
             "$a" ::= V "p" + 0 ;;
             ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("p" ::= V "p" + 1 ;;
             "p$b" ::= V "p$b" ;;
             "p$e" ::= V "p$e") ;;
            "cnt" ::= BV.sub 64 (V "cnt") 1 ;;
            WHEN (V "cnt" ==? 0) ("go" ::= 0))) ;;
         "i" ::= V "j" ;;
         "j" ::= BV.mul 64 (V "i") 2))) ;;
    "l" ::= BV.sub 64 (V "l") 1) ;;
  WHILE (V "nm" >? 1) (
    ("cnt" ::= V "sz" ;;
     ("t1" ::= V "k" + 0 ;;
      "t1$b" ::= V "k$b" ;;
      "t1$e" ::= V "k$e") ;;
     ("t2" ::= V "base" + BV.mul 64 (V "nm") (V "sz") ;;
      "t2$b" ::= V "base$b" ;;
      "t2$e" ::= V "base$e") ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       ("$a" ::= V "t2" + 0 ;;
        ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 1 <=? V "t2$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$v" ::= V "x" ;;
        "$a" ::= V "t1" + 0 ;;
        ASSERT (V "t1$b" <=? V "t1" + 0 &&? V "t1" + 0 + 1 <=? V "t1$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("t1" ::= V "t1" + 1 ;;
        "t1$b" ::= V "t1$b" ;;
        "t1$e" ::= V "t1$e") ;;
       ("t2" ::= V "t2" + 1 ;;
        "t2$b" ::= V "t2$b" ;;
        "t2$e" ::= V "t2$e") ;;
       "cnt" ::= BV.sub 64 (V "cnt") 1 ;;
       WHEN (V "cnt" ==? 0) ("go" ::= 0))) ;;
    ("cnt" ::= V "sz" ;;
     ("t1" ::= V "base" + BV.mul 64 (V "nm") (V "sz") ;;
      "t1$b" ::= V "base$b" ;;
      "t1$e" ::= V "base$e") ;;
     ("t2" ::= V "base" + V "sz" ;;
      "t2$b" ::= V "base$b" ;;
      "t2$e" ::= V "base$e") ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       ("$a" ::= V "t2" + 0 ;;
        ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 1 <=? V "t2$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$v" ::= V "x" ;;
        "$a" ::= V "t1" + 0 ;;
        ASSERT (V "t1$b" <=? V "t1" + 0 &&? V "t1" + 0 + 1 <=? V "t1$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("t1" ::= V "t1" + 1 ;;
        "t1$b" ::= V "t1$b" ;;
        "t1$e" ::= V "t1$e") ;;
       ("t2" ::= V "t2" + 1 ;;
        "t2$b" ::= V "t2$b" ;;
        "t2$e" ::= V "t2$e") ;;
       "cnt" ::= BV.sub 64 (V "cnt") 1 ;;
       WHEN (V "cnt" ==? 0) ("go" ::= 0))) ;;
    "nm" ::= BV.sub 64 (V "nm") 1 ;;
    "i" ::= 1 ;;
    "j" ::= 2 ;;
    WHILE (V "j" <=? V "nm") (
      (("p" ::= V "base" + BV.mul 64 (V "j") (V "sz") ;;
        "p$b" ::= V "base$b" ;;
        "p$e" ::= V "base$e") ;;
       WHEN (V "j" <? V "nm") (
         CALL "order_items" [V "p" + 0, V "p$b", V "p$e", V "p" + V "sz", V "p$b", V "p$e"] ;;
         WHEN (G "ret_order_items" <? 0) (
           ("p" ::= V "p" + V "sz" ;;
            "p$b" ::= V "p$b" ;;
            "p$e" ::= V "p$e") ;;
           "j" ::= BV.add 64 (V "j") 1))) ;;
      ("t" ::= V "base" + BV.mul 64 (V "i") (V "sz") ;;
       "t$b" ::= V "base$b" ;;
       "t$e" ::= V "base$e") ;;
      ("cnt" ::= V "sz" ;;
       ("t1" ::= V "t" + 0 ;;
        "t1$b" ::= V "t$b" ;;
        "t1$e" ::= V "t$e") ;;
       ("t2" ::= V "p" + 0 ;;
        "t2$b" ::= V "p$b" ;;
        "t2$e" ::= V "p$e") ;;
       "go" ::= 1 ;;
       WHILE (V "go" ==? 1) (
         ("$a" ::= V "t2" + 0 ;;
          ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 1 <=? V "t2$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("$v" ::= V "x" ;;
          "$a" ::= V "t1" + 0 ;;
          ASSERT (V "t1$b" <=? V "t1" + 0 &&? V "t1" + 0 + 1 <=? V "t1$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("t1" ::= V "t1" + 1 ;;
          "t1$b" ::= V "t1$b" ;;
          "t1$e" ::= V "t1$e") ;;
         ("t2" ::= V "t2" + 1 ;;
          "t2$b" ::= V "t2$b" ;;
          "t2$e" ::= V "t2$e") ;;
         "cnt" ::= BV.sub 64 (V "cnt") 1 ;;
         WHEN (V "cnt" ==? 0) ("go" ::= 0))) ;;
      "i" ::= V "j" ;;
      "j" ::= BV.mul 64 (V "i") 2) ;;
    "fl" ::= 1 ;;
    WHILE (V "fl" ==? 1) (
      "j" ::= V "i" ;;
      "i" ::= BV.udiv 64 (V "j") 2 ;;
      ("p" ::= V "base" + BV.mul 64 (V "j") (V "sz") ;;
       "p$b" ::= V "base$b" ;;
       "p$e" ::= V "base$e") ;;
      ("t" ::= V "base" + BV.mul 64 (V "i") (V "sz") ;;
       "t$b" ::= V "base$b" ;;
       "t$e" ::= V "base$e") ;;
      "lt" ::= 0 ;;
      IF (V "j" ==? 1) (
        "lt" ::= 1) (
        CALL "order_items" [V "k" + 0, V "k$b", V "k$e", V "t" + 0, V "t$b", V "t$e"] ;;
        WHEN (G "ret_order_items" <? 0) ("lt" ::= 1)) ;;
      IF (V "lt" ==? 1) (
        ("cnt" ::= V "sz" ;;
         ("t1" ::= V "p" + 0 ;;
          "t1$b" ::= V "p$b" ;;
          "t1$e" ::= V "p$e") ;;
         ("t2" ::= V "k" + 0 ;;
          "t2$b" ::= V "k$b" ;;
          "t2$e" ::= V "k$e") ;;
         "go" ::= 1 ;;
         WHILE (V "go" ==? 1) (
           ("$a" ::= V "t2" + 0 ;;
            ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 1 <=? V "t2$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           ("$v" ::= V "x" ;;
            "$a" ::= V "t1" + 0 ;;
            ASSERT (V "t1$b" <=? V "t1" + 0 &&? V "t1" + 0 + 1 <=? V "t1$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           ("t1" ::= V "t1" + 1 ;;
            "t1$b" ::= V "t1$b" ;;
            "t1$e" ::= V "t1$e") ;;
           ("t2" ::= V "t2" + 1 ;;
            "t2$b" ::= V "t2$b" ;;
            "t2$e" ::= V "t2$e") ;;
           "cnt" ::= BV.sub 64 (V "cnt") 1 ;;
           WHEN (V "cnt" ==? 0) ("go" ::= 0))) ;;
        "fl" ::= 0) (
        "cnt" ::= V "sz" ;;
        ("t1" ::= V "p" + 0 ;;
         "t1$b" ::= V "p$b" ;;
         "t1$e" ::= V "p$e") ;;
        ("t2" ::= V "t" + 0 ;;
         "t2$b" ::= V "t$b" ;;
         "t2$e" ::= V "t$e") ;;
        "go" ::= 1 ;;
        WHILE (V "go" ==? 1) (
          ("$a" ::= V "t2" + 0 ;;
           ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 1 <=? V "t2$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$v" ::= V "x" ;;
           "$a" ::= V "t1" + 0 ;;
           ASSERT (V "t1$b" <=? V "t1" + 0 &&? V "t1" + 0 + 1 <=? V "t1$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("t1" ::= V "t1" + 1 ;;
           "t1$b" ::= V "t1$b" ;;
           "t1$e" ::= V "t1$e") ;;
          ("t2" ::= V "t2" + 1 ;;
           "t2$b" ::= V "t2$b" ;;
           "t2$e" ::= V "t2$e") ;;
          "cnt" ::= BV.sub 64 (V "cnt") 1 ;;
          WHEN (V "cnt" ==? 0) ("go" ::= 0))))) ;;
  CALL "free" [V "k" + 0, V "k$b", V "k$e"] ;;
  G "ret_heap_order" ::= 0 ;;
  RET

def order_itemsBody : Cmd :=
  CALL "memcmp" [V "a" + 0, V "a$b", V "a$e", V "b" + 0, V "b$b", V "b$e", G "g_size"] ;;
  G "ret_order_items" ::= G "ret_memcmp" ;;
  RET

/-- Sorting an array of equal-size records in place with a heap (`heap_order`).
The harness: a record size `in[0] % 9`, the rest of the input as the
records (as many whole records as fit; `k % 4` records when the size is 0)
in a buffer of exactly their size; the comparison (`order_items`, the only
one passed) compares two records byte by byte with `memcmp` over the record
size (the global `g_size`); then one call. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_heap_order" : GVar), ("ret_order_items" : GVar), ("g_size" : GVar), ("ret_digit_char" : GVar), ("ret_hex_char" : GVar), ("ret_upper_char" : GVar), ("ret_graph_char" : GVar), ("ret_ascii_char" : GVar), ("ret_lower_of" : GVar), ("ret_text_order" : GVar), ("ret_text_order_n" : GVar), ("last_err" : GVar), ("ret_seek_char" : GVar), ("ret_seek_char$b" : GVar), ("ret_seek_char$e" : GVar), ("ret_grow_array" : GVar), ("ret_grow_array$b" : GVar), ("ret_grow_array$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("ret_star_buf" : GVar), ("ret_star_buf$b" : GVar), ("ret_star_buf$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("h_k" : GVar), ("h_a" : GVar), ("h_x" : GVar)]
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
    ("main", proc [] ["x", "k", "$a", "$v"] mainBody),
    ("heap_order", proc ["v", "v$b", "v$e", "nm", "sz"] [("base" : Var), ("base$b" : Var), ("base$e" : Var), ("k" : Var), ("k$b" : Var), ("k$e" : Var), ("p" : Var), ("p$b" : Var), ("p$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("t1" : Var), ("t1$b" : Var), ("t1$e" : Var), ("t2" : Var), ("t2$b" : Var), ("t2$e" : Var), ("cnt" : Var), ("i" : Var), ("j" : Var), ("l" : Var), ("tmp" : Var), ("x" : Var), ("go" : Var), ("fl" : Var), ("lt" : Var), ("$a" : Var), ("$v" : Var)] heap_orderBody),
    ("order_items", proc ["a", "a$b", "a$e", "b", "b$b", "b$e"] ["$a", "$v"] order_itemsBody)]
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

end LHL.Bench.Memsafe.T7891
