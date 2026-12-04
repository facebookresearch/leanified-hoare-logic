/-
  memsafe benchmark `memsafe_316`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T316Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T316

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
  CALL "malloc" [16] ;;
  (G "h_obj" ::= G "ret_malloc" + 0 ;;
   G "h_obj$b" ::= G "ret_malloc$b" ;;
   G "h_obj$e" ::= G "ret_malloc$e") ;;
  CALL "malloc" [G "$n" + 1] ;;
  (G "h_str" ::= G "ret_malloc" + 0 ;;
   G "h_str$b" ::= G "ret_malloc$b" ;;
   G "h_str$e" ::= G "ret_malloc$e") ;;
  IF (G "h_str" ==? 0) (
    G "h_nomem" ::= 1) (
    CALL "memcpy" [G "h_str" + 0, G "h_str$b", G "h_str$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "h_str" + G "$n" ;;
     ASSERT (G "h_str$b" <=? G "h_str" + G "$n" &&? G "h_str" + G "$n" + 1 <=? G "h_str$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    CALL "text_to_block" [G "h_str" + 0, G "h_str$b", G "h_str$e", G "h_obj" + 0, G "h_obj$b", G "h_obj$e"] ;;
    G "h_r" ::= G "ret_text_to_block")

def text_to_blockBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("m4" ::= 0 ;;
   "tail_done" ::= 0 ;;
   "zb" ::= 8 ;;
   (("s" ::= V "cp" + 0 ;;
     "s$b" ::= V "cp$b" ;;
     "s$e" ::= V "cp$e") ;;
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1) (
      (("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
      IF (V "c" ==? 0) (
        "go" ::= 0) (
        (("$a" ::= V "s" + 0 ;;
          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
        IF (V "c" ==? 58) (
          "zb" ::= BV.sub 32 (V "zb") 1 ;;
          "s" ::= V "s" + 1 ;;
          "s$b" ::= V "s$b" ;;
          "s$e" ::= V "s$e") (
          (("$a" ::= V "s" + 0 ;;
            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
          IF (V "c" ==? 46) (
            IF (V "zb" ==? 5 ||? V "zb" ==? 2) (
              "m4" ::= 1 ;;
              "zb" ::= BV.sub 32 (V "zb") 1 ;;
              "go" ::= 0) (
              G "ret_text_to_block" ::= 0 ;;
              G "stk_top" ::= V "$sp" ;;
              RET)) (
            (("$a" ::= V "s" + 0 ;;
              ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
            IF (!? (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57 ||? BV.cast 8 (V "c") >=? 97 &&? BV.cast 8 (V "c") <=? 102 ||? BV.cast 8 (V "c") >=? 65 &&? BV.cast 8 (V "c") <=? 70)) (
              "go" ::= 0) (
              "s" ::= V "s" + 1 ;;
              "s$b" ::= V "s$b" ;;
              "s$e" ::= V "s$e")))))) ;;
   ("ai" ::= 0 ;;
    "bi" ::= 0 ;;
    "bv" ::= 0 ;;
    ("s" ::= V "cp" + 0 ;;
     "s$b" ::= V "cp$b" ;;
     "s$e" ::= V "cp$e") ;;
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1) (
      (("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
      IF (V "c" ==? 0) (
        "go" ::= 0) (
        (("$a" ::= V "s" + 0 ;;
          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
        IF (V "c" ==? 58) (
          WHEN (V "a" !=? 0) (
            IF (BV.band 32 (V "bi") 1 !=? 0) (
              ("$a" ::= V "a" + 0 ;;
               "$v" ::= 16 ;;
               ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
               "q" ::= V "$a" ;;
               "q$b" ::= V "$a" ;;
               "q$e" ::= V "$a" + V "$v") ;;
              ("$a" ::= V "q" + 4 * V "ai" ;;
               ASSERT (V "q$b" <=? V "q" + 4 * V "ai" &&? V "q" + 4 * V "ai" + 4 <=? V "q$e") ;;
               "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              ("$a" ::= V "a" + 0 ;;
               "$v" ::= 16 ;;
               ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
               "q" ::= V "$a" ;;
               "q$b" ::= V "$a" ;;
               "q$e" ::= V "$a" + V "$v") ;;
              ("$v" ::= BV.bor 32 (V "t") (V "bv") ;;
               "$a" ::= V "q" + 4 * V "ai" ;;
               ASSERT (V "q$b" <=? V "q" + 4 * V "ai" &&? V "q" + 4 * V "ai" + 4 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               SKIP) ;;
              "ai" ::= BV.add 32 (V "ai") 1) (
              ("$a" ::= V "a" + 0 ;;
               "$v" ::= 16 ;;
               ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
               "q" ::= V "$a" ;;
               "q$b" ::= V "$a" ;;
               "q$e" ::= V "$a" + V "$v") ;;
              "$v" ::= BV.shl 32 (V "bv") 16 ;;
              "$a" ::= V "q" + 4 * V "ai" ;;
              ASSERT (V "q$b" <=? V "q" + 4 * V "ai" &&? V "q" + 4 * V "ai" + 4 <=? V "q$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              SKIP)) ;;
          "bi" ::= BV.add 32 (V "bi") 1 ;;
          "jump" ::= 0 ;;
          WHEN (V "m4" !=? 0 &&? V "bi" ==? 6) (
            CALL "alloca" [4] ;;
            ("w4" ::= G "ret_alloca" + 0 ;;
             "w4$b" ::= G "ret_alloca$b" ;;
             "w4$e" ::= G "ret_alloca$e") ;;
            CALL "text_to_word" [V "s" + 1, V "s$b", V "s$e", V "w4" + 0, V "w4$b", V "w4$e"] ;;
            "r4" ::= G "ret_text_to_word" ;;
            WHEN (V "r4" !=? 0) (
              IF (V "a" !=? 0) (
                ("$a" ::= V "w4" + 0 ;;
                 ASSERT (V "w4$b" <=? V "w4" + 0 &&? V "w4" + 0 + 4 <=? V "w4$e") ;;
                 "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                CALL "flip32" [V "t"] ;;
                ("$v" ::= G "ret_flip32" ;;
                 "$a" ::= V "a" + 12 ;;
                 ASSERT (V "a$b" <=? V "a" + 12 &&? V "a" + 12 + 4 <=? V "a$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                 "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                 SKIP) ;;
                "bi" ::= BV.add 32 (V "bi") 1 ;;
                "tail_done" ::= 1 ;;
                "go" ::= 0 ;;
                "jump" ::= 1) (
                G "ret_text_to_block" ::= 1 ;;
                G "stk_top" ::= V "$sp" ;;
                RET))) ;;
          WHEN (V "jump" ==? 0) (
            "bv" ::= 0 ;;
            WHEN (V "bi" >? 7) (
              G "ret_text_to_block" ::= 0 ;;
              G "stk_top" ::= V "$sp" ;;
              RET) ;;
            (("$a" ::= V "s" + 1 ;;
              ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
            WHEN (V "c" ==? 58) (
              (("$a" ::= V "s" + 2 ;;
                ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
                "c" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
              WHEN (V "c" ==? 58) (
                G "ret_text_to_block" ::= 0 ;;
                G "stk_top" ::= V "$sp" ;;
                RET) ;;
              ("s" ::= V "s" + 1 ;;
               "s$b" ::= V "s$b" ;;
               "s$e" ::= V "s$e") ;;
              WHILE (V "zb" >? 0) (
                "zb" ::= BV.sub 32 (V "zb") 1 ;;
                IF (BV.band 32 (V "bi") 1 !=? 0) (
                  "ai" ::= BV.add 32 (V "ai") 1) (
                  WHEN (V "a" !=? 0) (
                    ("$a" ::= V "a" + 0 ;;
                     "$v" ::= 16 ;;
                     ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
                     "q" ::= V "$a" ;;
                     "q$b" ::= V "$a" ;;
                     "q$e" ::= V "$a" + V "$v") ;;
                    "$v" ::= 0 ;;
                    "$a" ::= V "q" + 4 * V "ai" ;;
                    ASSERT (V "q$b" <=? V "q" + 4 * V "ai" &&? V "q" + 4 * V "ai" + 4 <=? V "q$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    SKIP)) ;;
                "bi" ::= BV.add 32 (V "bi") 1 ;;
                WHEN (V "bi" >? 7) (
                  G "ret_text_to_block" ::= 0 ;;
                  G "stk_top" ::= V "$sp" ;;
                  RET))) ;;
            "s" ::= V "s" + 1 ;;
            "s$b" ::= V "s$b" ;;
            "s$e" ::= V "s$e")) (
          (("$a" ::= V "s" + 0 ;;
            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
          IF (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57 ||? BV.cast 8 (V "c") >=? 97 &&? BV.cast 8 (V "c") <=? 102 ||? BV.cast 8 (V "c") >=? 65 &&? BV.cast 8 (V "c") <=? 70) (
            ((("$a" ::= V "s" + 0 ;;
               ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
             IF (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57) (
               (("$a" ::= V "s" + 0 ;;
                 ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
               "t" ::= V "c" - 48) (
               (("$a" ::= V "s" + 0 ;;
                 ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
               IF (BV.cast 8 (V "c") >=? 97 &&? BV.cast 8 (V "c") <=? 122) (
                 (("$a" ::= V "s" + 0 ;;
                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                 "t" ::= 10 + (V "c" - 97)) (
                 (("$a" ::= V "s" + 0 ;;
                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                 "t" ::= 10 + (V "c" - 65)))) ;;
            "bv" ::= BV.add 32 (BV.shl 32 (V "bv") 4) (V "t") ;;
            "s" ::= V "s" + 1 ;;
            "s$b" ::= V "s$b" ;;
            "s$e" ::= V "s$e") (
            "go" ::= 0))))) ;;
   WHEN (V "a" !=? 0) (
     WHEN (V "tail_done" ==? 0) (
       IF (BV.band 32 (V "bi") 1 !=? 0) (
         ("$a" ::= V "a" + 0 ;;
          "$v" ::= 16 ;;
          ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
          "q" ::= V "$a" ;;
          "q$b" ::= V "$a" ;;
          "q$e" ::= V "$a" + V "$v") ;;
         ("$a" ::= V "q" + 4 * V "ai" ;;
          ASSERT (V "q$b" <=? V "q" + 4 * V "ai" &&? V "q" + 4 * V "ai" + 4 <=? V "q$e") ;;
          "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         ("$a" ::= V "a" + 0 ;;
          "$v" ::= 16 ;;
          ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
          "q" ::= V "$a" ;;
          "q$b" ::= V "$a" ;;
          "q$e" ::= V "$a" + V "$v") ;;
         ("$v" ::= BV.bor 32 (V "t") (V "bv") ;;
          "$a" ::= V "q" + 4 * V "ai" ;;
          ASSERT (V "q$b" <=? V "q" + 4 * V "ai" &&? V "q" + 4 * V "ai" + 4 <=? V "q$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
         "ai" ::= BV.add 32 (V "ai") 1) (
         ("$a" ::= V "a" + 0 ;;
          "$v" ::= 16 ;;
          ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
          "q" ::= V "$a" ;;
          "q$b" ::= V "$a" ;;
          "q$e" ::= V "$a" + V "$v") ;;
         "$v" ::= BV.shl 32 (V "bv") 16 ;;
         "$a" ::= V "q" + 4 * V "ai" ;;
         ASSERT (V "q$b" <=? V "q" + 4 * V "ai" &&? V "q" + 4 * V "ai" + 4 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP)) ;;
     "ai" ::= 0 ;;
     WHILE (V "ai" <? 4) (
       ("$a" ::= V "a" + 0 ;;
        "$v" ::= 16 ;;
        ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
        "q" ::= V "$a" ;;
        "q$b" ::= V "$a" ;;
        "q$e" ::= V "$a" + V "$v") ;;
       ("$a" ::= V "q" + 4 * V "ai" ;;
        ASSERT (V "q$b" <=? V "q" + 4 * V "ai" &&? V "q" + 4 * V "ai" + 4 <=? V "q$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       CALL "flip32" [V "t"] ;;
       ("$a" ::= V "a" + 0 ;;
        "$v" ::= 16 ;;
        ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
        "q" ::= V "$a" ;;
        "q$b" ::= V "$a" ;;
        "q$e" ::= V "$a" + V "$v") ;;
       ("$v" ::= G "ret_flip32" ;;
        "$a" ::= V "q" + 4 * V "ai" ;;
        ASSERT (V "q$b" <=? V "q" + 4 * V "ai" &&? V "q" + 4 * V "ai" + 4 <=? V "q$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       "ai" ::= V "ai" + 1)) ;;
   WHEN (V "bi" !=? 7) (
     G "ret_text_to_block" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   G "ret_text_to_block" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def flip32Body : Cmd :=
  G "ret_flip32" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 255) 24) (BV.shl 32 (BV.band 32 (V "x") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "x") 16711680) 8) (BV.lshr 32 (BV.band 32 (V "x") 4278190080) 24)) ;;
  RET

def text_to_wordBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [16] ;;
   ("nums" ::= G "ret_alloca" + 0 ;;
    "nums$b" ::= G "ret_alloca$b" ;;
    "nums$e" ::= G "ret_alloca$e") ;;
   ("pp" ::= V "nums" + 0 ;;
    "pp$b" ::= V "nums$b" ;;
    "pp$e" ::= V "nums$e") ;;
   (("$a" ::= V "cp" + 0 ;;
     ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     WHEN (!? (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57)) (
       G "ret_text_to_word" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "val" ::= 0 ;;
     "base" ::= 10 ;;
     WHEN (V "c" ==? 48) (
       (("cp" ::= V "cp" + 1 ;;
         "cp$b" ::= V "cp$b" ;;
         "cp$e" ::= V "cp$e") ;;
        ("$a" ::= V "cp" + 0 ;;
         ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
       IF (V "c" ==? 120 ||? V "c" ==? 88) (
         "base" ::= 16 ;;
         ("cp" ::= V "cp" + 1 ;;
          "cp$b" ::= V "cp$b" ;;
          "cp$e" ::= V "cp$e") ;;
         ("$a" ::= V "cp" + 0 ;;
          ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) (
         "base" ::= 8)) ;;
     ("go2" ::= 1 ;;
      WHILE (V "go2" ==? 1) (
        IF (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57) (
          IF (V "base" ==? 8 &&? V "c" - 48 >=? 8) (
            "go2" ::= 0) (
            "val" ::= BV.add 32 (BV.mul 32 (V "val") (V "base")) (V "c" - 48) ;;
            ("cp" ::= V "cp" + 1 ;;
             "cp$b" ::= V "cp$b" ;;
             "cp$e" ::= V "cp$e") ;;
            ("$a" ::= V "cp" + 0 ;;
             ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "c" >=? 128) ("c" ::= V "c" - 256))) (
          IF (V "base" ==? 16 &&? (BV.cast 8 (V "c") >=? 48 &&? BV.cast 8 (V "c") <=? 57 ||? BV.cast 8 (V "c") >=? 97 &&? BV.cast 8 (V "c") <=? 102 ||? BV.cast 8 (V "c") >=? 65 &&? BV.cast 8 (V "c") <=? 70)) (
            IF (BV.cast 8 (V "c") >=? 97 &&? BV.cast 8 (V "c") <=? 122) (
              "t" ::= 97) (
              "t" ::= 65) ;;
            "val" ::= BV.bor 32 (BV.shl 32 (V "val") 4) (V "c" + 10 - V "t") ;;
            ("cp" ::= V "cp" + 1 ;;
             "cp$b" ::= V "cp$b" ;;
             "cp$e" ::= V "cp$e") ;;
            ("$a" ::= V "cp" + 0 ;;
             ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) (
            "go2" ::= 0)))) ;;
     IF (V "c" ==? 46) (
       WHEN (V "nums" + 12 <=? V "pp") (
         G "ret_text_to_word" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$v" ::= V "val" ;;
        "$a" ::= V "pp" + 0 ;;
        ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 4 <=? V "pp$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       ("pp" ::= V "pp" + 4 ;;
        "pp$b" ::= V "pp$b" ;;
        "pp$e" ::= V "pp$e") ;;
       ("cp" ::= V "cp" + 1 ;;
        "cp$b" ::= V "cp$b" ;;
        "cp$e" ::= V "cp$e") ;;
       ("$a" ::= V "cp" + 0 ;;
        ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) (
       "go" ::= 0)) ;;
   WHEN (V "c" !=? 0 &&? !? (V "c" ==? 32 ||? V "c" ==? 12 ||? V "c" ==? 10 ||? V "c" ==? 13 ||? V "c" ==? 9 ||? V "c" ==? 11)) (
     G "ret_text_to_word" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "k" ::= (V "pp" - V "nums") / 4 + 1 ;;
   IF (V "k" ==? 0) (
     G "ret_text_to_word" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     IF (V "k" ==? 1) (
       SKIP) (
       IF (V "k" ==? 2) (
         WHEN (V "val" >? 16777215) (
           G "ret_text_to_word" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         ("$a" ::= V "nums" + 0 ;;
          ASSERT (V "nums$b" <=? V "nums" + 0 &&? V "nums" + 0 + 4 <=? V "nums$e") ;;
          "p0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "p0" >? 255) (
           G "ret_text_to_word" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         ("$a" ::= V "nums" + 0 ;;
          ASSERT (V "nums$b" <=? V "nums" + 0 &&? V "nums" + 0 + 4 <=? V "nums$e") ;;
          "p0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         "val" ::= BV.bor 32 (V "val") (BV.shl 32 (V "p0") 24)) (
         IF (V "k" ==? 3) (
           WHEN (V "val" >? 65535) (
             G "ret_text_to_word" ::= 0 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) ;;
           ("$a" ::= V "nums" + 0 ;;
            ASSERT (V "nums$b" <=? V "nums" + 0 &&? V "nums" + 0 + 4 <=? V "nums$e") ;;
            "p0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           IF (V "p0" >? 255) (
             G "ret_text_to_word" ::= 0 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) (
             ("$a" ::= V "nums" + 4 ;;
              ASSERT (V "nums$b" <=? V "nums" + 4 &&? V "nums" + 4 + 4 <=? V "nums$e") ;;
              "p1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHEN (V "p1" >? 255) (
               G "ret_text_to_word" ::= 0 ;;
               G "stk_top" ::= V "$sp" ;;
               RET)) ;;
           ("$a" ::= V "nums" + 0 ;;
            ASSERT (V "nums$b" <=? V "nums" + 0 &&? V "nums" + 0 + 4 <=? V "nums$e") ;;
            "p0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           ("$a" ::= V "nums" + 4 ;;
            ASSERT (V "nums$b" <=? V "nums" + 4 &&? V "nums" + 4 + 4 <=? V "nums$e") ;;
            "p1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           "val" ::= BV.bor 32 (V "val") (BV.bor 32 (BV.shl 32 (V "p0") 24) (BV.shl 32 (V "p1") 16))) (
           WHEN (V "k" ==? 4) (
             WHEN (V "val" >? 255) (
               G "ret_text_to_word" ::= 0 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) ;;
             ("$a" ::= V "nums" + 0 ;;
              ASSERT (V "nums$b" <=? V "nums" + 0 &&? V "nums" + 0 + 4 <=? V "nums$e") ;;
              "p0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             IF (V "p0" >? 255) (
               G "ret_text_to_word" ::= 0 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) (
               ("$a" ::= V "nums" + 4 ;;
                ASSERT (V "nums$b" <=? V "nums" + 4 &&? V "nums" + 4 + 4 <=? V "nums$e") ;;
                "p1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               IF (V "p1" >? 255) (
                 G "ret_text_to_word" ::= 0 ;;
                 G "stk_top" ::= V "$sp" ;;
                 RET) (
                 ("$a" ::= V "nums" + 8 ;;
                  ASSERT (V "nums$b" <=? V "nums" + 8 &&? V "nums" + 8 + 4 <=? V "nums$e") ;;
                  "p2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                 WHEN (V "p2" >? 255) (
                   G "ret_text_to_word" ::= 0 ;;
                   G "stk_top" ::= V "$sp" ;;
                   RET))) ;;
             ("$a" ::= V "nums" + 0 ;;
              ASSERT (V "nums$b" <=? V "nums" + 0 &&? V "nums" + 0 + 4 <=? V "nums$e") ;;
              "p0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             ("$a" ::= V "nums" + 4 ;;
              ASSERT (V "nums$b" <=? V "nums" + 4 &&? V "nums" + 4 + 4 <=? V "nums$e") ;;
              "p1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             ("$a" ::= V "nums" + 8 ;;
              ASSERT (V "nums$b" <=? V "nums" + 8 &&? V "nums" + 8 + 4 <=? V "nums$e") ;;
              "p2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             "val" ::= BV.bor 32 (V "val") (BV.bor 32 (BV.bor 32 (BV.shl 32 (V "p0") 24) (BV.shl 32 (V "p1") 16)) (BV.shl 32 (V "p2") 8))))))) ;;
   WHEN (V "w" !=? 0) (
     CALL "flip32" [V "val"] ;;
     "$v" ::= G "ret_flip32" ;;
     "$a" ::= V "w" + 0 ;;
     ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 4 <=? V "w$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   G "ret_text_to_word" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def word_to_textBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("word" ::= G "ret_alloca" + 0 ;;
    "word$b" ::= G "ret_alloca$b" ;;
    "word$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [3] ;;
   ("inv" ::= G "ret_alloca" + 0 ;;
    "inv$b" ::= G "ret_alloca$b" ;;
    "inv$e" ::= G "ret_alloca$e") ;;
   "len" ::= 0 ;;
   ("$a" ::= V "w" + 0 ;;
    ASSERT (V "w$b" <=? V "w" + 0 &&? V "w" + 0 + 4 <=? V "w$e") ;;
    "sa" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$v" ::= V "sa" ;;
    "$a" ::= V "word" + 0 ;;
    ASSERT (V "word$b" <=? V "word" + 0 &&? V "word" + 0 + 4 <=? V "word$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("rp" ::= V "buf" + 0 ;;
    "rp$b" ::= V "buf$b" ;;
    "rp$e" ::= V "buf$e") ;;
   ("ap" ::= V "word" + 0 ;;
    "ap$b" ::= V "word$b" ;;
    "ap$e" ::= V "word$e") ;;
   "n" ::= 0 ;;
   WHILE (V "n" <? 4) (
     "i" ::= 0 ;;
     "d" ::= 1 ;;
     WHILE (V "d" ==? 1) (
       ("$a" ::= V "ap" + 0 ;;
        ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 1 <=? V "ap$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "rem" ::= BV.urem 8 (V "x") 10 ;;
       ("$a" ::= V "ap" + 0 ;;
        ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 1 <=? V "ap$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$v" ::= BV.udiv 8 (V "x") 10 ;;
        "$a" ::= V "ap" + 0 ;;
        ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 1 <=? V "ap$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 48 + V "rem" ;;
        "$a" ::= V "inv" + V "i" ;;
        ASSERT (V "inv$b" <=? V "inv" + V "i" &&? V "inv" + V "i" + 1 <=? V "inv$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "i" ::= BV.add 8 (V "i") 1 ;;
       ("$a" ::= V "ap" + 0 ;;
        ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 1 <=? V "ap$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "x" ==? 0) ("d" ::= 0)) ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       IF (V "i" !=? 0) (
         "i" ::= BV.sub 8 (V "i") 1 ;;
         IF (V "cap" <=? V "len") (
           "len" ::= V "len" + 1 ;;
           (G "ret_word_to_text" ::= 0 ;;
            G "ret_word_to_text$b" ::= 0 ;;
            G "ret_word_to_text$e" ::= 0) ;;
           G "stk_top" ::= V "$sp" ;;
           RET) (
           "len" ::= V "len" + 1) ;;
         ("$a" ::= V "inv" + V "i" ;;
          ASSERT (V "inv$b" <=? V "inv" + V "i" &&? V "inv" + V "i" + 1 <=? V "inv$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("$v" ::= V "x" ;;
          "$a" ::= V "rp" + 0 ;;
          ASSERT (V "rp$b" <=? V "rp" + 0 &&? V "rp" + 0 + 1 <=? V "rp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "rp" ::= V "rp" + 1 ;;
         "rp$b" ::= V "rp$b" ;;
         "rp$e" ::= V "rp$e") (
         "i" ::= 255 ;;
         "go" ::= 0)) ;;
     IF (V "cap" <=? V "len") (
       "len" ::= V "len" + 1 ;;
       (G "ret_word_to_text" ::= 0 ;;
        G "ret_word_to_text$b" ::= 0 ;;
        G "ret_word_to_text$e" ::= 0) ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       "len" ::= V "len" + 1) ;;
     ("$v" ::= 46 ;;
      "$a" ::= V "rp" + 0 ;;
      ASSERT (V "rp$b" <=? V "rp" + 0 &&? V "rp" + 0 + 1 <=? V "rp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("rp" ::= V "rp" + 1 ;;
      "rp$b" ::= V "rp$b" ;;
      "rp$e" ::= V "rp$e") ;;
     ("ap" ::= V "ap" + 1 ;;
      "ap$b" ::= V "ap$b" ;;
      "ap$e" ::= V "ap$e") ;;
     "n" ::= V "n" + 1) ;;
   ("rp" ::= V "rp" + -1 ;;
    "rp$b" ::= V "rp$b" ;;
    "rp$e" ::= V "rp$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "rp" + 0 ;;
    ASSERT (V "rp$b" <=? V "rp" + 0 &&? V "rp" + 0 + 1 <=? V "rp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   (G "ret_word_to_text" ::= V "buf" + 0 ;;
    G "ret_word_to_text$b" ::= V "buf$b" ;;
    G "ret_word_to_text$e" ::= V "buf$e") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- A reader of the colon-separated hexadecimal text form of a 128-bit value,
`text_to_block(cp, a)`, on the input as a C string (a copy of the input in a
buffer of `n + 1` bytes, terminated); the value is written to a fresh
16-byte object. The copy, whose size grows with the input, is checked for
NULL.

* The value `a` is a structure holding one array field of four 32-bit words
 (offset 0, 16 bytes), indexed by computed values: every such access goes
 through `NARROW` to the field.
* A first pass counts the colons into `zb` (eight minus their number,
 32-bit unsigned, so it may wrap), stopping at the first character that is
 neither a colon nor a hexadecimal digit; a dot there, when the count is 5
 or 2, sets `m4` (the tail may be dotted text) and decrements the count, and
 is otherwise malformed.
* The second pass accumulates each group of hexadecimal digits in `bv` and
 stores it at each colon: the high half of word `ai` for an even group
 index `bi`, the low half (or-ed in, then `ai` advances) for an odd one. A
 double colon fills the `zb` groups it stands for with zeros. When `m4` is
 set and the sixth group starts, the rest is read by the dotted-text reader
 of the library code into an address-taken local; on success its word,
 byte-swapped, is the last word and the code jumps over the final store
 (the C's `goto`, here the flag `tail_done`).
* Each read of `*s` in the C is one load (`rd`).
* Every word is then byte-swapped in place, and the result is 1 when exactly
 eight groups were read. The C's `for (s = cp; *s != 0; s++)` loops with
 `break` run while `go` is 1, and skip the step after a `break`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_flip32" : GVar), ("ret_text_to_word" : GVar), ("ret_word_to_text" : GVar), ("ret_word_to_text$b" : GVar), ("ret_word_to_text$e" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("h_str" : GVar), ("h_str$b" : GVar), ("h_str$e" : GVar), ("h_obj" : GVar), ("h_obj$b" : GVar), ("h_obj$e" : GVar), ("ret_text_to_block" : GVar)]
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
    (("text_to_block", proc ["cp", "cp$b", "cp$e", "a", "a$b", "a$e"] [("zb" : Var), ("m4" : Var), ("ai" : Var), ("bi" : Var), ("bv" : Var), ("c" : Var), ("t" : Var), ("go" : Var), ("jump" : Var), ("tail_done" : Var), ("r4" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("w4" : Var), ("w4$b" : Var), ("w4$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] text_to_blockBody) : PName × Proc),
    (("flip32", proc ["x"] ["$a", "$v"] flip32Body) : PName × Proc),
    (("text_to_word", proc ["cp", "cp$b", "cp$e", "w", "w$b", "w$e"] [("val" : Var), ("base" : Var), ("c" : Var), ("go" : Var), ("go2" : Var), ("t" : Var), ("k" : Var), ("p0" : Var), ("p1" : Var), ("p2" : Var), ("nums" : Var), ("nums$b" : Var), ("nums$e" : Var), ("pp" : Var), ("pp$b" : Var), ("pp$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] text_to_wordBody) : PName × Proc),
    (("word_to_text", proc ["w", "w$b", "w$e", "buf", "buf$b", "buf$e", "cap"] [("sa" : Var), ("rem" : Var), ("n" : Var), ("i" : Var), ("len" : Var), ("x" : Var), ("d" : Var), ("go" : Var), ("inv" : Var), ("inv$b" : Var), ("inv$e" : Var), ("rp" : Var), ("rp$b" : Var), ("rp$e" : Var), ("ap" : Var), ("ap$b" : Var), ("ap$e" : Var), ("word" : Var), ("word$b" : Var), ("word$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] word_to_textBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T316
