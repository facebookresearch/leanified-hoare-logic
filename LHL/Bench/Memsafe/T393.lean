/-
  memsafe benchmark `memsafe_393`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T393Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T393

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
  IF (G "$n" <? 2) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_b0" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     G "h_b1" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_opt" ::= BV.band 32 (BV.bor 32 (G "h_b0") (BV.shl 32 (G "h_b1") 8)) (BV.compl 32 8) ;;
    G "h_m" ::= BV.udiv 64 (BV.sub 64 (G "$n") 2) 3 ;;
    CALL "malloc" [BV.add 64 (BV.mul 64 4 (G "h_m")) 1] ;;
    (G "h_a" ::= G "ret_malloc" + 0 ;;
     G "h_a$b" ::= G "ret_malloc$b" ;;
     G "h_a$e" ::= G "ret_malloc$e") ;;
    IF (G "h_a" ==? 0) (
      G "h_nomem" ::= 1) (
      G "h_i" ::= 0 ;;
      WHILE (G "h_i" <? G "h_m") (
        ("$a" ::= G "$in" + (2 + 3 * G "h_i") ;;
         ASSERT (G "$in$b" <=? G "$in" + (2 + 3 * G "h_i") &&? G "$in" + (2 + 3 * G "h_i") + 1 <=? G "$in$e") ;;
         G "h_b0" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= G "$in" + (3 + 3 * G "h_i") ;;
         ASSERT (G "$in$b" <=? G "$in" + (3 + 3 * G "h_i") &&? G "$in" + (3 + 3 * G "h_i") + 1 <=? G "$in$e") ;;
         G "h_b1" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= G "$in" + (4 + 3 * G "h_i") ;;
         ASSERT (G "$in$b" <=? G "$in" + (4 + 3 * G "h_i") &&? G "$in" + (4 + 3 * G "h_i") + 1 <=? G "$in$e") ;;
         G "h_b2" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_v" ::= BV.bor 32 (BV.bor 32 (G "h_b0") (BV.shl 32 (G "h_b1") 8)) (BV.shl 32 (G "h_b2") 16) ;;
        ("$v" ::= BV.urem 32 (G "h_v") 1114112 ;;
         "$a" ::= G "h_a" + 4 * G "h_i" ;;
         ASSERT (G "h_a$b" <=? G "h_a" + 4 * G "h_i" &&? G "h_a" + 4 * G "h_i" + 4 <=? G "h_a$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        G "h_i" ::= BV.add 64 (G "h_i") 1) ;;
      CALL "pack_scalars" [G "h_a" + 0, G "h_a$b", G "h_a$e", G "h_m", G "h_opt"] ;;
      G "h_r" ::= G "ret_pack_scalars"))

def clean_scalarsBody : Cmd :=
  WHEN (BV.band 32 (V "opt") (BV.bor 32 (BV.bor 32 128 256) 512) !=? 0) (
    "wr" ::= 0 ;;
    "rd" ::= 0 ;;
    WHILE (V "rd" <? V "len") (
      (("$a" ::= V "a" + 4 * V "rd" ;;
        ASSERT (V "a$b" <=? V "a" + 4 * V "rd" &&? V "a" + 4 * V "rd" + 4 <=? V "a$e") ;;
        "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "v" >=? 2147483648) ("v" ::= V "v" - 4294967296)) ;;
      WHEN (V "v" ==? 13 &&? V "rd" <? V "len" - 1) (
        (("$a" ::= V "a" + 4 * (V "rd" + 1) ;;
          ASSERT (V "a$b" <=? V "a" + 4 * (V "rd" + 1) &&? V "a" + 4 * (V "rd" + 1) + 4 <=? V "a$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "c" >=? 2147483648) ("c" ::= V "c" - 4294967296)) ;;
        WHEN (V "c" ==? 10) ("rd" ::= V "rd" + 1)) ;;
      IF (V "v" ==? 10 ||? V "v" ==? 13 ||? V "v" ==? 133 ||? BV.band 32 (V "opt") 512 !=? 0 &&? (V "v" ==? 11 ||? V "v" ==? 12)) (
        IF (BV.band 32 (V "opt") 128 !=? 0) (
          IF (BV.band 32 (V "opt") 256 !=? 0) (
            ("$v" ::= 10 ;;
             "$a" ::= V "a" + 4 * V "wr" ;;
             ASSERT (V "a$b" <=? V "a" + 4 * V "wr" &&? V "a" + 4 * V "wr" + 4 <=? V "a$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            "wr" ::= V "wr" + 1) (
            ("$v" ::= 8232 ;;
             "$a" ::= V "a" + 4 * V "wr" ;;
             ASSERT (V "a$b" <=? V "a" + 4 * V "wr" &&? V "a" + 4 * V "wr" + 4 <=? V "a$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            "wr" ::= V "wr" + 1)) (
          IF (BV.band 32 (V "opt") 256 !=? 0) (
            ("$v" ::= 8233 ;;
             "$a" ::= V "a" + 4 * V "wr" ;;
             ASSERT (V "a$b" <=? V "a" + 4 * V "wr" &&? V "a" + 4 * V "wr" + 4 <=? V "a$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            "wr" ::= V "wr" + 1) (
            ("$v" ::= 32 ;;
             "$a" ::= V "a" + 4 * V "wr" ;;
             ASSERT (V "a$b" <=? V "a" + 4 * V "wr" &&? V "a" + 4 * V "wr" + 4 <=? V "a$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            "wr" ::= V "wr" + 1))) (
        IF (BV.band 32 (V "opt") 512 !=? 0 &&? (V "v" >=? 0 &&? V "v" <? 32 ||? V "v" >=? 127 &&? V "v" <? 160)) (
          IF (V "v" ==? 9) (
            ("$v" ::= 32 ;;
             "$a" ::= V "a" + 4 * V "wr" ;;
             ASSERT (V "a$b" <=? V "a" + 4 * V "wr" &&? V "a" + 4 * V "wr" + 4 <=? V "a$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            "wr" ::= V "wr" + 1) (
            WHEN (BV.band 32 (V "opt") 2048 !=? 0 &&? V "wr" >? 0) (
              (("$a" ::= V "a" + 4 * (V "wr" - 1) ;;
                ASSERT (V "a$b" <=? V "a" + 4 * (V "wr" - 1) &&? V "a" + 4 * (V "wr" - 1) + 4 <=? V "a$e") ;;
                "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               WHEN (V "c" >=? 2147483648) ("c" ::= V "c" - 4294967296)) ;;
              WHEN (V "c" ==? -1) ("wr" ::= V "wr" - 1)))) (
          ("$v" ::= V "v" ;;
           "$a" ::= V "a" + 4 * V "wr" ;;
           ASSERT (V "a$b" <=? V "a" + 4 * V "wr" &&? V "a" + 4 * V "wr" + 4 <=? V "a$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          "wr" ::= V "wr" + 1)) ;;
      "rd" ::= V "rd" + 1) ;;
    "len" ::= V "wr") ;;
  WHEN (BV.band 32 (V "opt") 8 !=? 0) FAIL ;;
  G "ret_clean_scalars" ::= V "len" ;;
  RET

def put_scalarBody : Cmd :=
  IF (V "v" <? 0) (
    G "ret_put_scalar" ::= 0 ;;
    RET) (
    IF (V "v" <? 128) (
      ("$v" ::= V "v" ;;
       "$a" ::= V "out" + 0 ;;
       ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_put_scalar" ::= 1 ;;
      RET) (
      IF (V "v" <? 2048) (
        ("$v" ::= 192 + BV.lshr 32 (V "v") 6 ;;
         "$a" ::= V "out" + 0 ;;
         ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
         "$a" ::= V "out" + 1 ;;
         ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        G "ret_put_scalar" ::= 2 ;;
        RET) (
        IF (V "v" <? 65536) (
          ("$v" ::= 224 + BV.lshr 32 (V "v") 12 ;;
           "$a" ::= V "out" + 0 ;;
           ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 6) 63 ;;
           "$a" ::= V "out" + 1 ;;
           ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
           "$a" ::= V "out" + 2 ;;
           ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          G "ret_put_scalar" ::= 3 ;;
          RET) (
          IF (V "v" <? 1114112) (
            ("$v" ::= 240 + BV.lshr 32 (V "v") 18 ;;
             "$a" ::= V "out" + 0 ;;
             ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 12) 63 ;;
             "$a" ::= V "out" + 1 ;;
             ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 6) 63 ;;
             "$a" ::= V "out" + 2 ;;
             ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
             "$a" ::= V "out" + 3 ;;
             ASSERT (V "out$b" <=? V "out" + 3 &&? V "out" + 3 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            G "ret_put_scalar" ::= 4 ;;
            RET) (
            G "ret_put_scalar" ::= 0 ;;
            RET)))))

def put_scalar_markBody : Cmd :=
  IF (V "v" <? 0) (
    IF (V "v" ==? -1) (
      ("$v" ::= 255 ;;
       "$a" ::= V "out" + 0 ;;
       ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_put_scalar_mark" ::= 1 ;;
      RET) (
      G "ret_put_scalar_mark" ::= 0 ;;
      RET)) (
    IF (V "v" <? 128) (
      ("$v" ::= V "v" ;;
       "$a" ::= V "out" + 0 ;;
       ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_put_scalar_mark" ::= 1 ;;
      RET) (
      IF (V "v" <? 2048) (
        ("$v" ::= 192 + BV.lshr 32 (V "v") 6 ;;
         "$a" ::= V "out" + 0 ;;
         ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
         "$a" ::= V "out" + 1 ;;
         ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        G "ret_put_scalar_mark" ::= 2 ;;
        RET) (
        IF (V "v" <? 65536) (
          ("$v" ::= 224 + BV.lshr 32 (V "v") 12 ;;
           "$a" ::= V "out" + 0 ;;
           ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 6) 63 ;;
           "$a" ::= V "out" + 1 ;;
           ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
           "$a" ::= V "out" + 2 ;;
           ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          G "ret_put_scalar_mark" ::= 3 ;;
          RET) (
          IF (V "v" <? 1114112) (
            ("$v" ::= 240 + BV.lshr 32 (V "v") 18 ;;
             "$a" ::= V "out" + 0 ;;
             ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 12) 63 ;;
             "$a" ::= V "out" + 1 ;;
             ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 6) 63 ;;
             "$a" ::= V "out" + 2 ;;
             ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
             "$a" ::= V "out" + 3 ;;
             ASSERT (V "out$b" <=? V "out" + 3 &&? V "out" + 3 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            G "ret_put_scalar_mark" ::= 4 ;;
            RET) (
            G "ret_put_scalar_mark" ::= 0 ;;
            RET)))))

def pack_scalarsBody : Cmd :=
  CALL "clean_scalars" [V "a" + 0, V "a$b", V "a$e", V "len", V "opt"] ;;
  "len" ::= G "ret_clean_scalars" ;;
  WHEN (V "len" <? 0) (
    G "ret_pack_scalars" ::= V "len" ;;
    RET) ;;
  "wr" ::= 0 ;;
  IF (BV.band 32 (V "opt") 2048 !=? 0) (
    "rd" ::= 0 ;;
    WHILE (V "rd" <? V "len") (
      (("$a" ::= V "a" + 4 * V "rd" ;;
        ASSERT (V "a$b" <=? V "a" + 4 * V "rd" &&? V "a" + 4 * V "rd" + 4 <=? V "a$e") ;;
        "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "v" >=? 2147483648) ("v" ::= V "v" - 4294967296)) ;;
      CALL "put_scalar_mark" [V "v", V "a" + V "wr", V "a$b", V "a$e"] ;;
      "wr" ::= V "wr" + G "ret_put_scalar_mark" ;;
      "rd" ::= V "rd" + 1)) (
    "rd" ::= 0 ;;
    WHILE (V "rd" <? V "len") (
      (("$a" ::= V "a" + 4 * V "rd" ;;
        ASSERT (V "a$b" <=? V "a" + 4 * V "rd" &&? V "a" + 4 * V "rd" + 4 <=? V "a$e") ;;
        "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "v" >=? 2147483648) ("v" ::= V "v" - 4294967296)) ;;
      CALL "put_scalar" [V "v", V "a" + V "wr", V "a$b", V "a$e"] ;;
      "wr" ::= V "wr" + G "ret_put_scalar" ;;
      "rd" ::= V "rd" + 1)) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "a" + V "wr" ;;
   ASSERT (V "a$b" <=? V "a" + V "wr" &&? V "a" + V "wr" + 1 <=? V "a$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_pack_scalars" ::= V "wr" ;;
  RET

/-- `pack_scalars` of the library code in place: `opt` is `in[0] | in[1] << 8`
with the bit `M_JOIN` cleared, then `m = (n - 2) / 3` values of three input
bytes each, `(b0 | b1 << 8 | b2 << 16) mod 0x110000` (so every entry lies in
0..0x10ffff, the range the procedure is documented to accept), stored in a
buffer of `4 * m + 1` bytes, one byte more than the entries (checked for
NULL, as its size grows with the input). An input of fewer than 2 bytes stops
at once (`h_short`). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_clean_scalars" : GVar), ("ret_put_scalar" : GVar), ("ret_put_scalar_mark" : GVar), ("ret_pack_scalars" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_b0" : GVar), ("h_b1" : GVar), ("h_b2" : GVar), ("h_opt" : GVar), ("h_m" : GVar), ("h_i" : GVar), ("h_v" : GVar), ("h_r" : GVar), ("h_a" : GVar), ("h_a$b" : GVar), ("h_a$e" : GVar)]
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
    (("clean_scalars", proc ["a", "a$b", "a$e", "len", "opt"] ["rd", "wr", "v", "c", "$a", "$v"] clean_scalarsBody) : PName × Proc),
    (("put_scalar", proc ["v", "out", "out$b", "out$e"] ["$a", "$v"] put_scalarBody) : PName × Proc),
    (("put_scalar_mark", proc ["v", "out", "out$b", "out$e"] ["$a", "$v"] put_scalar_markBody) : PName × Proc),
    (("pack_scalars", proc ["a", "a$b", "a$e", "len", "opt"] ["rd", "wr", "v", "$a", "$v"] pack_scalarsBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T393
