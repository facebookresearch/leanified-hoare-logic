/-
  memsafe benchmark `memsafe_7103`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7103Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7103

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
  IF (G "$n" <? 13) (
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
    (G "h_ta" ::= 0 ;;
     G "h_ta$b" ::= 0 ;;
     G "h_ta$e" ::= 0) ;;
    (G "h_tc" ::= 0 ;;
     G "h_tc$b" ::= 0 ;;
     G "h_tc$e" ::= 0) ;;
    WHEN (BV.band 32 (V "x") 128 ==? 0) (
      CALL "malloc" [256] ;;
      G "h_ta" ::= G "ret_malloc" + 0 ;;
      G "h_ta$b" ::= G "ret_malloc$b" ;;
      G "h_ta$e" ::= G "ret_malloc$e") ;;
    WHEN (BV.band 32 (V "z") 1 ==? 0) (
      CALL "malloc" [10] ;;
      G "h_tc" ::= G "ret_malloc" + 0 ;;
      G "h_tc$b" ::= G "ret_malloc$b" ;;
      G "h_tc$e" ::= G "ret_malloc$e") ;;
    IF (G "h_c" ==? 0 ||? G "h_d" ==? 0 ||? BV.band 32 (V "x") 128 ==? 0 &&? G "h_ta" ==? 0 ||? BV.band 32 (V "z") 1 ==? 0 &&? G "h_tc" ==? 0) (
      G "h_nomem" ::= 1) (
      WHEN (G "h_ta" !=? 0) (
        "j" ::= 0 ;;
        WHILE (V "j" <? 256) (
          IF (G "$n" >? 13) (
            ("$a" ::= G "$in" + (13 + V "j" % (G "$n" - 13)) ;;
             ASSERT (G "$in$b" <=? G "$in" + (13 + V "j" % (G "$n" - 13)) &&? G "$in" + (13 + V "j" % (G "$n" - 13)) + 1 <=? G "$in$e") ;;
             "k" ::= A "mem" (V "$a") + 256 * 0) ;;
            "$v" ::= V "k" ;;
            "$a" ::= G "h_ta" + V "j" ;;
            ASSERT (G "h_ta$b" <=? G "h_ta" + V "j" &&? G "h_ta" + V "j" + 1 <=? G "h_ta$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) (
            "$v" ::= BV.band 32 (V "j") 255 ;;
            "$a" ::= G "h_ta" + V "j" ;;
            ASSERT (G "h_ta$b" <=? G "h_ta" + V "j" &&? G "h_ta" + V "j" + 1 <=? G "h_ta$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
          "j" ::= V "j" + 1)) ;;
      WHEN (G "h_tc" !=? 0) (
        ("$a" ::= G "$in" + 3 ;;
         ASSERT (G "$in$b" <=? G "$in" + 3 &&? G "$in" + 3 + 1 <=? G "$in$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= V "a" ;;
         "$a" ::= G "h_tc" + 0 ;;
         ASSERT (G "h_tc$b" <=? G "h_tc" + 0 &&? G "h_tc" + 0 + 1 <=? G "h_tc$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "j" ::= 0 ;;
        WHILE (V "j" <? 4) (
          ("$a" ::= G "$in" + (4 + 2 * V "j") ;;
           ASSERT (G "$in$b" <=? G "$in" + (4 + 2 * V "j") &&? G "$in" + (4 + 2 * V "j") + 1 <=? G "$in$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= G "$in" + (5 + 2 * V "j") ;;
           ASSERT (G "$in$b" <=? G "$in" + (5 + 2 * V "j") &&? G "$in" + (5 + 2 * V "j") + 1 <=? G "$in$e") ;;
           "b" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$v" ::= V "a" + 256 * V "b" ;;
           "$a" ::= G "h_tc" + (2 + 2 * V "j") ;;
           ASSERT (G "h_tc$b" <=? G "h_tc" + (2 + 2 * V "j") &&? G "h_tc" + (2 + 2 * V "j") + 2 <=? G "h_tc$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           SKIP) ;;
          "j" ::= V "j" + 1)) ;;
      ("$v" ::= BV.band 32 (V "x") 7 ;;
       "$a" ::= G "h_d" + 37 ;;
       ASSERT (G "h_d$b" <=? G "h_d" + 37 &&? G "h_d" + 37 + 1 <=? G "h_d$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= BV.shl 32 1 (BV.lshr 32 (V "x") 3 % 5) ;;
       "$a" ::= G "h_d" + 36 ;;
       ASSERT (G "h_d$b" <=? G "h_d" + 36 &&? G "h_d" + 36 + 1 <=? G "h_d$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      IF (BV.band 32 (V "z") 4 !=? 0) (
        "$v" ::= 16384 ;;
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
      IF (BV.band 32 (V "z") 2 !=? 0) (
        G "h_ex" ::= 0 ;;
        G "h_ex$b" ::= 0 ;;
        G "h_ex$e" ::= 0) (
        G "h_ex" ::= G "$in" + 13 ;;
        G "h_ex$b" ::= G "$in$b" ;;
        G "h_ex$e" ::= G "$in$e") ;;
      IF (V "y" >=? 128) ("k" ::= V "y" - 256) ("k" ::= V "y") ;;
      CALL "put_opq" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_ta" + 0, G "h_ta$b", G "h_ta$e", V "k", G "h_tc" + 0, G "h_tc$b", G "h_tc$e"] ;;
      WHEN (G "g_jmp" ==? 0) (
        CALL "put_opq" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_ta" + 0, G "h_ta$b", G "h_ta$e", BV.lshr 32 (V "z") 3, 0, 0, 0]) ;;
      WHEN (G "g_jmp" ==? 0) (
        CALL "put_ext" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", G "$n" - 13, G "h_ex" + 0, G "h_ex$b", G "h_ex$e"] ;;
        CALL "put_ext" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", (G "$n" - 13) / 2, G "h_ex" + 0, G "h_ex$b", G "h_ex$e"] ;;
        ("$a" ::= G "h_d" + 8 ;;
         ASSERT (G "h_d$b" <=? G "h_d" + 8 &&? G "h_d" + 8 + 4 <=? G "h_d$e") ;;
         G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$a" ::= G "h_d" + 252 ;;
         ASSERT (G "h_d$b" <=? G "h_d" + 252 &&? G "h_d" + 252 + 4 <=? G "h_d$e") ;;
         G "h_f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$a" ::= G "h_d" + 34 ;;
         ASSERT (G "h_d$b" <=? G "h_d" + 34 &&? G "h_d" + 34 + 2 <=? G "h_d$e") ;;
         G "h_nt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= G "h_d" + 144 ;;
         ASSERT (G "h_d$b" <=? G "h_d" + 144 &&? G "h_d" + 144 + 8 <=? G "h_d$e") ;;
         G "h_pa" ::= A "mem" (V "$a") ;;
         G "h_pa$b" ::= A "mbase" (V "$a") ;;
         G "h_pa$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= G "h_c" + 800 ;;
         ASSERT (G "h_c$b" <=? G "h_c" + 800 &&? G "h_c" + 800 + 8 <=? G "h_c$e") ;;
         G "h_pb" ::= A "mem" (V "$a") ;;
         G "h_pb$b" ::= A "mbase" (V "$a") ;;
         G "h_pb$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= G "h_d" + 152 ;;
         ASSERT (G "h_d$b" <=? G "h_d" + 152 &&? G "h_d" + 152 + 1 <=? G "h_d$e") ;;
         G "h_c0" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= G "h_d" + (152 + 2) ;;
         ASSERT (G "h_d$b" <=? G "h_d" + (152 + 2) &&? G "h_d" + (152 + 2) + 2 <=? G "h_d$e") ;;
         G "h_c1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= G "h_d" + (152 + 4) ;;
         ASSERT (G "h_d$b" <=? G "h_d" + (152 + 4) &&? G "h_d" + (152 + 4) + 2 <=? G "h_d$e") ;;
         G "h_c2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= G "h_d" + (152 + 6) ;;
         ASSERT (G "h_d$b" <=? G "h_d" + (152 + 6) &&? G "h_d" + (152 + 6) + 2 <=? G "h_d$e") ;;
         G "h_c3" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= G "h_d" + (152 + 8) ;;
         ASSERT (G "h_d$b" <=? G "h_d" + (152 + 8) &&? G "h_d" + (152 + 8) + 2 <=? G "h_d$e") ;;
         G "h_c4" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= G "h_d" + 196 ;;
         ASSERT (G "h_d$b" <=? G "h_d" + 196 &&? G "h_d" + 196 + 4 <=? G "h_d$e") ;;
         G "h_ne" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$a" ::= G "h_d" + 200 ;;
         ASSERT (G "h_d$b" <=? G "h_d" + 200 &&? G "h_d" + 200 + 8 <=? G "h_d$e") ;;
         G "h_pe" ::= A "mem" (V "$a") ;;
         G "h_pe$b" ::= A "mbase" (V "$a") ;;
         G "h_pe$e" ::= A "mend" (V "$a")) ;;
        CALL "ds_drop" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_d" + 0, G "h_d$b", G "h_d$e", 65535, -1] ;;
        ("$a" ::= G "h_d" + 8 ;;
         ASSERT (G "h_d$b" <=? G "h_d" + 8 &&? G "h_d" + 8 + 4 <=? G "h_d$e") ;;
         G "h_v2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "$a" ::= G "h_d" + 252 ;;
        ASSERT (G "h_d$b" <=? G "h_d" + 252 &&? G "h_d" + 252 + 4 <=? G "h_d$e") ;;
        G "h_f2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0))))))

def put_opqBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (WHEN (V "c" ==? 0 ||? V "d" ==? 0) (
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "ta" !=? 0) (
     CALL "alloca" [256] ;;
     ("st" ::= G "ret_alloca" + 0 ;;
      "st$b" ::= G "ret_alloca$b" ;;
      "st$e" ::= G "ret_alloca$e") ;;
     WHEN (V "k" >? 0 &&? V "k" <=? 256) (
       CALL "memcpy" [V "st" + 0, V "st$b", V "st$e", V "ta" + 0, V "ta$b", V "ta$e", V "k"]) ;;
     CALL "ds_drop" [V "c" + 0, V "c$b", V "c$e", V "d" + 0, V "d$b", V "d$e", 8192, 0] ;;
     IF (V "k" >? 0 &&? V "k" <=? 256) (
       (CALL "m_must" [V "c" + 0, V "c$b", V "c$e", 256] ;;
        WHEN (G "g_jmp" ==? 1) (
          G "stk_top" ::= V "$sp" ;;
          RET) ;;
        ("q" ::= G "ret_m_must" + 0 ;;
         "q$b" ::= G "ret_m_must$b" ;;
         "q$e" ::= G "ret_m_must$e") ;;
        CALL "memset" [V "q" + 0, V "q$b", V "q$e", 255, 256] ;;
        CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "st" + 0, V "st$b", V "st$e", V "k"]) ;;
       ("$v" ::= V "q" ;;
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
       (("$a" ::= V "d" + 252 ;;
         ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "$v" ::= BV.bor 32 (V "x") 8192 ;;
        "$a" ::= V "d" + 252 ;;
        ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       (("$a" ::= V "d" + 8 ;;
         ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "$v" ::= BV.bor 32 (V "x") 16 ;;
        "$a" ::= V "d" + 8 ;;
        ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       ("$a" ::= V "c" + 800 ;;
        ASSERT (V "c$b" <=? V "c" + 800 &&? V "c" + 800 + 8 <=? V "c$e") ;;
        "q" ::= A "mem" (V "$a") ;;
        "q$b" ::= A "mbase" (V "$a") ;;
        "q$e" ::= A "mend" (V "$a")) ;;
       CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
       (CALL "m_must" [V "c" + 0, V "c$b", V "c$e", 256] ;;
        WHEN (G "g_jmp" ==? 1) (
          G "stk_top" ::= V "$sp" ;;
          RET) ;;
        ("q" ::= G "ret_m_must" + 0 ;;
         "q$b" ::= G "ret_m_must$b" ;;
         "q$e" ::= G "ret_m_must$e") ;;
        CALL "memset" [V "q" + 0, V "q$b", V "q$e", 255, 256] ;;
        CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "st" + 0, V "st$b", V "st$e", V "k"]) ;;
       "$v" ::= V "q" ;;
       "$a" ::= V "c" + 800 ;;
       ASSERT (V "c$b" <=? V "c" + 800 &&? V "c" + 800 + 8 <=? V "c$e") ;;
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
       ("$a" ::= V "c" + 800 ;;
        ASSERT (V "c$b" <=? V "c" + 800 &&? V "c" + 800 + 8 <=? V "c$e") ;;
        "q" ::= A "mem" (V "$a") ;;
        "q$b" ::= A "mbase" (V "$a") ;;
        "q$e" ::= A "mend" (V "$a")) ;;
       CALL "m_free" [V "c" + 0, V "c$b", V "c$e", V "q" + 0, V "q$b", V "q$e"] ;;
       ("q" ::= 0 ;;
        "q$b" ::= 0 ;;
        "q$e" ::= 0) ;;
       "$v" ::= V "q" ;;
       "$a" ::= V "c" + 800 ;;
       ASSERT (V "c$b" <=? V "c" + 800 &&? V "c" + 800 + 8 <=? V "c$e") ;;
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
       SKIP)) ;;
   WHEN (V "tc" !=? 0) (
     ("$a" ::= V "d" + 36 ;;
      ASSERT (V "d$b" <=? V "d" + 36 &&? V "d" + 36 + 1 <=? V "d$e") ;;
      "bd" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "bd" <? 16) (
       "mx" ::= BV.shl 32 1 (V "bd") - 1 ;;
       ("$a" ::= V "d" + 37 ;;
        ASSERT (V "d$b" <=? V "d" + 37 &&? V "d" + 37 + 1 <=? V "d$e") ;;
        "ct" ::= A "mem" (V "$a") + 256 * 0) ;;
       "w" ::= 0 ;;
       IF (V "ct" ==? 0) (
         ("$a" ::= V "tc" + 8 ;;
          ASSERT (V "tc$b" <=? V "tc" + 8 &&? V "tc" + 8 + 2 <=? V "tc$e") ;;
          "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         WHEN (V "mx" <? V "s") ("w" ::= 1)) (
         WHEN (V "ct" ==? 2) (
           ("$a" ::= V "tc" + 2 ;;
            ASSERT (V "tc$b" <=? V "tc" + 2 &&? V "tc" + 2 + 2 <=? V "tc$e") ;;
            "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
           IF (V "mx" <? V "s") (
             "w" ::= 1) (
             ("$a" ::= V "tc" + 4 ;;
              ASSERT (V "tc$b" <=? V "tc" + 4 &&? V "tc" + 4 + 2 <=? V "tc$e") ;;
              "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             IF (V "mx" <? V "s") (
               "w" ::= 1) (
               ("$a" ::= V "tc" + 6 ;;
                ASSERT (V "tc$b" <=? V "tc" + 6 &&? V "tc" + 6 + 2 <=? V "tc$e") ;;
                "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
               WHEN (V "mx" <? V "s") ("w" ::= 1))))) ;;
       WHEN (V "w" ==? 1) (CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0])) ;;
     ("q" ::= V "d" + 152 ;;
      "q$b" ::= V "d$b" ;;
      "q$e" ::= V "d$e") ;;
     CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "tc" + 0, V "tc$b", V "tc$e", 10] ;;
     WHEN (V "k" ==? 0) ("k" ::= 1)) ;;
   ("$v" ::= BV.cast 16 (V "k") ;;
    "$a" ::= V "d" + 34 ;;
    ASSERT (V "d$b" <=? V "d" + 34 &&? V "d" + 34 + 2 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   WHEN (V "k" !=? 0) (
     (("$a" ::= V "d" + 252 ;;
       ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "$v" ::= BV.bor 32 (V "x") 8192 ;;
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
     "$v" ::= BV.bor 32 (V "x") 16 ;;
     "$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP)) ;;
  G "stk_top" ::= V "$sp"

def put_extBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "d" ==? 0) RET ;;
  ("$a" ::= V "c" + 300 ;;
   ASSERT (V "c$b" <=? V "c" + 300 &&? V "c" + 300 + 4 <=? V "c$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (BV.band 32 (V "x") 16384 !=? 0 ||? V "p" ==? 0) RET ;;
  CALL "m_try" [V "c" + 0, V "c$b", V "c$e", V "k"] ;;
  ("q" ::= G "ret_m_try" + 0 ;;
   "q$b" ::= G "ret_m_try$b" ;;
   "q$e" ::= G "ret_m_try$e") ;;
  WHEN (V "q" ==? 0) (
    CALL "note" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "p" + 0, V "p$b", V "p$e", V "k"] ;;
  CALL "ds_drop" [V "c" + 0, V "c$b", V "c$e", V "d" + 0, V "d$b", V "d$e", 32768, 0] ;;
  ("$v" ::= V "k" ;;
   "$a" ::= V "d" + 196 ;;
   ASSERT (V "d$b" <=? V "d" + 196 &&? V "d" + 196 + 4 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "q" ;;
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
  (("$a" ::= V "d" + 252 ;;
    ASSERT (V "d$b" <=? V "d" + 252 &&? V "d" + 252 + 4 <=? V "d$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "$v" ::= BV.bor 32 (V "x") 32768 ;;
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
  "$v" ::= BV.bor 32 (V "x") 65536 ;;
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

def m_mustBody : Cmd :=
  WHEN (V "c" ==? 0) (
    (G "ret_m_must" ::= 0 ;;
     G "ret_m_must$b" ::= 0 ;;
     G "ret_m_must$e" ::= 0) ;;
    RET) ;;
  CALL "m_base" [V "c" + 0, V "c$b", V "c$e", V "n"] ;;
  ("r" ::= G "ret_m_base" + 0 ;;
   "r$b" ::= G "ret_m_base$b" ;;
   "r$e" ::= G "ret_m_base$e") ;;
  WHEN (V "r" ==? 0) (
    CALL "fail" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0] ;;
    RET) ;;
  (G "ret_m_must" ::= V "r" + 0 ;;
   G "ret_m_must$b" ::= V "r$b" ;;
   G "ret_m_must$e" ::= V "r$e") ;;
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

/-- Storing the transparency data and an attached data block in an image
description.

* `put_opq(c, d, ta, k, tc)`: with an alpha source `ta`: copies its first
 `k` bytes aside (when `0 < k <= 256`), releases the description's alpha
 table; then for such `k` gives the description and the context each a
 fresh 256-byte table of 0xff holding those bytes (`fail` when out of
 memory; release bit 0x2000, valid bit 0x10), else drops the context's
 table. With an alpha colour `tc` (10 bytes: index, then red, green, blue,
 gray as 16-bit values): a warning when a sample exceeds the depth's
 maximum (depth below 16; gray for kind 0, red/green/blue for kind 2),
 copies it in, and counts at least 1. Stores the count (16 bits) and, when
 not 0, sets release bit 0x2000 and valid bit 0x10.
* `put_ext(c, d, k, p)`: unless the context's mode has 0x4000 or `p` is
 NULL, a fresh copy of `k` bytes (a warning when out of memory), the previous
 block released; release bit 0x8000, valid bit 0x10000.

The harness: `n >= 13`; the description's kind `in[0] & 7` and depth `1 <<
((in[0] >> 3) % 5)`; the alpha source NULL when `in[0] & 0x80`, else 256
bytes (byte `j` is `in[13 + j % (n - 13)]`, or `j & 0xff` when `n = 13`);
the colour NULL when `in[2] & 1`, else a fresh record of `in[3]`,
`in[4..5]`, `in[6..7]`, `in[8..9]`, `in[10..11]`; the context's mode 0x4000
when `in[2] & 4`; the block source NULL when `in[2] & 2`, else `in + 13`, of
`n - 13` bytes. Calls `put_opq(source, (signed) in[1], colour)`,
`put_opq(source, in[2] >> 3, NULL)`, `put_ext(n - 13)`, `put_ext((n - 13)
/ 2)`. Printed: the valid bits, the release bits, the count, both alpha
tables (or "-"), the colour's fields, the block length and bytes (or "-");
then, after `ds_drop(all, -1)`, the valid and release bits. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_m_base" : GVar), ("ret_m_base$b" : GVar), ("ret_m_base$e" : GVar), ("ret_m_must" : GVar), ("ret_m_must$b" : GVar), ("ret_m_must$e" : GVar), ("ret_m_zero" : GVar), ("ret_m_zero$b" : GVar), ("ret_m_zero$e" : GVar), ("ret_m_try" : GVar), ("ret_m_try$b" : GVar), ("ret_m_try$e" : GVar), ("ret_m_arr_chk" : GVar), ("ret_m_arr_chk$b" : GVar), ("ret_m_arr_chk$e" : GVar), ("ret_m_arr" : GVar), ("ret_m_arr$b" : GVar), ("ret_m_arr$e" : GVar), ("ret_m_rearr" : GVar), ("ret_m_rearr$b" : GVar), ("ret_m_rearr$e" : GVar), ("ret_mk_desc" : GVar), ("ret_mk_desc$b" : GVar), ("ret_mk_desc$e" : GVar), ("ret_cat_cap" : GVar), ("ret_num_str" : GVar), ("ret_num_str$b" : GVar), ("ret_num_str$e" : GVar), ("g_dig" : GVar), ("g_dig$b" : GVar), ("g_dig$e" : GVar), ("g_par" : GVar), ("g_par$b" : GVar), ("g_par$e" : GVar), ("ret_mk_str" : GVar), ("ret_mk_str$b" : GVar), ("ret_mk_str$e" : GVar), ("ret_mk_stars" : GVar), ("ret_mk_stars$b" : GVar), ("ret_mk_stars$e" : GVar), ("ret_mk_ctx" : GVar), ("ret_mk_ctx$b" : GVar), ("ret_mk_ctx$e" : GVar), ("ret_mk_t8" : GVar), ("ret_mk_t8$b" : GVar), ("ret_mk_t8$e" : GVar), ("ret_mk_t16" : GVar), ("ret_mk_t16$b" : GVar), ("ret_mk_t16$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_ta" : GVar), ("h_ta$b" : GVar), ("h_ta$e" : GVar), ("h_tb" : GVar), ("h_tb$b" : GVar), ("h_tb$e" : GVar), ("h_tc" : GVar), ("h_tc$b" : GVar), ("h_tc$e" : GVar), ("h_td" : GVar), ("h_td$b" : GVar), ("h_td$e" : GVar), ("h_te" : GVar), ("h_te$b" : GVar), ("h_te$e" : GVar), ("h_tf" : GVar), ("h_tf$b" : GVar), ("h_tf$e" : GVar), ("h_sh" : GVar), ("g_jmp" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_ex" : GVar), ("h_ex$b" : GVar), ("h_ex$e" : GVar), ("h_pa" : GVar), ("h_pa$b" : GVar), ("h_pa$e" : GVar), ("h_pb" : GVar), ("h_pb$b" : GVar), ("h_pb$e" : GVar), ("h_pe" : GVar), ("h_pe$b" : GVar), ("h_pe$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_v" : GVar), ("h_f" : GVar), ("h_nt" : GVar), ("h_c0" : GVar), ("h_c1" : GVar), ("h_c2" : GVar), ("h_c3" : GVar), ("h_c4" : GVar), ("h_ne" : GVar), ("h_v2" : GVar), ("h_f2" : GVar)]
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
    (("main", proc [] ["x", "y", "z", "k", "j", "a", "b", "$a", "$v"] mainBody) : PName × Proc),
    (("put_opq", proc ["c", "c$b", "c$e", "d", "d$b", "d$e", "ta", "ta$b", "ta$e", "k", "tc", "tc$b", "tc$e"] ["st", "st$b", "st$e", "q", "q$b", "q$e", "x", "bd", "ct", "mx", "s", "w", "$a", "$v", "$sp"] put_opqBody) : PName × Proc),
    (("put_ext", proc ["c", "c$b", "c$e", "d", "d$b", "d$e", "k", "p", "p$b", "p$e"] ["q", "q$b", "q$e", "x", "$a", "$v"] put_extBody) : PName × Proc),
    (("m_base", proc ["c", "c$b", "c$e", "n"] ["f", "f$b", "f$e", "$a", "$v"] m_baseBody) : PName × Proc),
    (("m_must", proc ["c", "c$b", "c$e", "n"] ["r", "r$b", "r$e", "$a", "$v"] m_mustBody) : PName × Proc),
    (("m_try", proc ["c", "c$b", "c$e", "n"] ["r", "r$b", "r$e", "$a", "$v"] m_tryBody) : PName × Proc),
    (("m_free", proc ["c", "c$b", "c$e", "p", "p$b", "p$e"] ["f", "f$b", "f$e", "$a", "$v"] m_freeBody) : PName × Proc),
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

end LHL.Bench.Memsafe.T7103
