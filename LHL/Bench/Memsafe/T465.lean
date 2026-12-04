/-
  memsafe benchmark `memsafe_465`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T465Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T465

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
  (CALL "galloc" [8] ;;
   (G "g_prefix" ::= G "ret_galloc" + 0 ;;
    G "g_prefix$b" ::= G "ret_galloc$b" ;;
    G "g_prefix$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 58 ;;
    "$a" ::= G "g_prefix" + 0 ;;
    ASSERT (G "g_prefix$b" <=? G "g_prefix" + 0 &&? G "g_prefix" + 0 + 1 <=? G "g_prefix$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 58 ;;
    "$a" ::= G "g_prefix" + 1 ;;
    ASSERT (G "g_prefix$b" <=? G "g_prefix" + 1 &&? G "g_prefix" + 1 + 1 <=? G "g_prefix$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 70 ;;
    "$a" ::= G "g_prefix" + 2 ;;
    ASSERT (G "g_prefix$b" <=? G "g_prefix" + 2 &&? G "g_prefix" + 2 + 1 <=? G "g_prefix$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 70 ;;
    "$a" ::= G "g_prefix" + 3 ;;
    ASSERT (G "g_prefix$b" <=? G "g_prefix" + 3 &&? G "g_prefix" + 3 + 1 <=? G "g_prefix$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 70 ;;
    "$a" ::= G "g_prefix" + 4 ;;
    ASSERT (G "g_prefix$b" <=? G "g_prefix" + 4 &&? G "g_prefix" + 4 + 1 <=? G "g_prefix$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 70 ;;
    "$a" ::= G "g_prefix" + 5 ;;
    ASSERT (G "g_prefix$b" <=? G "g_prefix" + 5 &&? G "g_prefix" + 5 + 1 <=? G "g_prefix$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 58 ;;
    "$a" ::= G "g_prefix" + 6 ;;
    ASSERT (G "g_prefix$b" <=? G "g_prefix" + 6 &&? G "g_prefix" + 6 + 1 <=? G "g_prefix$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_prefix" + 7 ;;
    ASSERT (G "g_prefix$b" <=? G "g_prefix" + 7 &&? G "g_prefix" + 7 + 1 <=? G "g_prefix$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  CALL "malloc" [16] ;;
  (G "h_obj" ::= G "ret_malloc" + 0 ;;
   G "h_obj$b" ::= G "ret_malloc$b" ;;
   G "h_obj$e" ::= G "ret_malloc$e") ;;
  IF (G "$n" <? 17) (
    G "h_short" ::= 1) (
    CALL "memcpy" [G "h_obj" + 0, G "h_obj$b", G "h_obj$e", G "$in" + 0, G "$in$b", G "$in$e", 16] ;;
    ("$a" ::= G "$in" + 16 ;;
     ASSERT (G "$in$b" <=? G "$in" + 16 &&? G "$in" + 16 + 1 <=? G "$in$e") ;;
     G "h_cap" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "malloc" [G "h_cap"] ;;
    (G "h_buf" ::= G "ret_malloc" + 0 ;;
     G "h_buf$b" ::= G "ret_malloc$b" ;;
     G "h_buf$e" ::= G "ret_malloc$e") ;;
    CALL "block_to_text" [G "h_obj" + 0, G "h_obj$b", G "h_obj$e", G "h_buf" + 0, G "h_buf$b", G "h_buf$e", G "h_cap"] ;;
    G "h_res" ::= G "ret_block_to_text" + 0 ;;
    G "h_res$b" ::= G "ret_block_to_text$b" ;;
    G "h_res$e" ::= G "ret_block_to_text$e")

def block_to_textBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("$a" ::= V "a" + 0 ;;
    ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 4 <=? V "a$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "m" ::= 0 ;;
   WHEN (V "t" ==? 0) (
     ("$a" ::= V "a" + 4 ;;
      ASSERT (V "a$b" <=? V "a" + 4 &&? V "a" + 4 + 4 <=? V "a$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "t" ==? 0) (
       ("$a" ::= V "a" + 8 ;;
        ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 4 <=? V "a$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "t" ==? 4294901760) ("m" ::= 1))) ;;
   WHEN (V "m" ==? 1) (
     CALL "alloca" [4] ;;
     ("w4" ::= G "ret_alloca" + 0 ;;
      "w4$b" ::= G "ret_alloca$b" ;;
      "w4$e" ::= G "ret_alloca$e") ;;
     ("b4" ::= V "buf" + 7 ;;
      "b4$b" ::= V "buf$b" ;;
      "b4$e" ::= V "buf$e") ;;
     "bl4" ::= BV.cast 32 (BV.add 64 (BV.sub 64 (BV.cast 64 (V "cap")) 8) 1) ;;
     WHEN (V "bl4" >=? 2147483648) ("bl4" ::= V "bl4" - 4294967296) ;;
     WHEN (V "cap" <? 8) (
       (G "ret_block_to_text" ::= 0 ;;
        G "ret_block_to_text$b" ::= 0 ;;
        G "ret_block_to_text$e" ::= 0) ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     CALL "memcpy" [V "buf" + 0, V "buf$b", V "buf$e", G "g_prefix" + 0, G "g_prefix$b", G "g_prefix$e", 8] ;;
     ("$a" ::= V "a" + 12 ;;
      ASSERT (V "a$b" <=? V "a" + 12 &&? V "a" + 12 + 4 <=? V "a$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= V "t" ;;
      "$a" ::= V "w4" + 0 ;;
      ASSERT (V "w4$b" <=? V "w4" + 0 &&? V "w4" + 0 + 4 <=? V "w4$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     CALL "word_to_text" [V "w4" + 0, V "w4$b", V "w4$e", V "b4" + 0, V "b4$b", V "b4$e", V "bl4"] ;;
     WHEN (G "ret_word_to_text" !=? V "b4") (
       (G "ret_block_to_text" ::= 0 ;;
        G "ret_block_to_text$b" ::= 0 ;;
        G "ret_block_to_text$e" ::= 0) ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     (G "ret_block_to_text" ::= V "buf" + 0 ;;
      G "ret_block_to_text$b" ::= V "buf$b" ;;
      G "ret_block_to_text$e" ::= V "buf$e") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   "ebf" ::= 0 ;;
   "bi" ::= 0 ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1 &&? V "bi" <? 8) (
     (("$a" ::= V "a" + 0 ;;
       "$v" ::= 16 ;;
       ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$a" ::= V "q" + 4 * BV.lshr 32 (V "bi") 1 ;;
       ASSERT (V "q$b" <=? V "q" + 4 * BV.lshr 32 (V "bi") 1 &&? V "q" + 4 * BV.lshr 32 (V "bi") 1 + 4 <=? V "q$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      CALL "flip32" [V "t"] ;;
      "bv" ::= G "ret_flip32" ;;
      WHEN (BV.band 32 (V "bi") 1 ==? 0) ("bv" ::= BV.lshr 32 (V "bv") 16) ;;
      "bv" ::= BV.band 32 (V "bv") 65535) ;;
     "skip" ::= 0 ;;
     IF (V "bv" ==? 0) (
       IF (V "bi" ==? 7 &&? V "ebf" ==? 1) (
         (("$v" ::= 58 ;;
           "$a" ::= V "buf" + V "i" ;;
           ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "i" ::= V "i" + 1 ;;
          WHEN (V "cap" <=? V "i") (
            (G "ret_block_to_text" ::= 0 ;;
             G "ret_block_to_text$b" ::= 0 ;;
             G "ret_block_to_text$e" ::= 0) ;;
            G "stk_top" ::= V "$sp" ;;
            RET)) ;;
         "go" ::= 0) (
         IF (V "ebf" ==? 0) (
           (("$a" ::= V "a" + 0 ;;
             "$v" ::= 16 ;;
             ASSERT (V "$v" >=? 0 &&? V "a$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "a$e") ;;
             "q" ::= V "$a" ;;
             "q$b" ::= V "$a" ;;
             "q$e" ::= V "$a" + V "$v") ;;
            ("$a" ::= V "q" + 4 * BV.lshr 32 (BV.add 32 (V "bi") 1) 1 ;;
             ASSERT (V "q$b" <=? V "q" + 4 * BV.lshr 32 (BV.add 32 (V "bi") 1) 1 &&? V "q" + 4 * BV.lshr 32 (BV.add 32 (V "bi") 1) 1 + 4 <=? V "q$e") ;;
             "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            CALL "flip32" [V "t"] ;;
            "nv" ::= G "ret_flip32" ;;
            WHEN (BV.band 32 (V "bi") 1 ==? 1) ("nv" ::= BV.lshr 32 (V "nv") 16) ;;
            "nv" ::= BV.band 32 (V "nv") 65535) ;;
           WHEN (V "nv" ==? 0) (
             "ebf" ::= 1 ;;
             (("$v" ::= 58 ;;
               "$a" ::= V "buf" + V "i" ;;
               ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "i" ::= V "i" + 1 ;;
              WHEN (V "cap" <=? V "i") (
                (G "ret_block_to_text" ::= 0 ;;
                 G "ret_block_to_text$b" ::= 0 ;;
                 G "ret_block_to_text$e" ::= 0) ;;
                G "stk_top" ::= V "$sp" ;;
                RET)) ;;
             "skip" ::= 1)) (
           WHEN (V "ebf" ==? 1) ("skip" ::= 1)))) (
       WHEN (V "ebf" ==? 1) ("ebf" ::= 2)) ;;
     WHEN (V "go" ==? 1 &&? V "skip" ==? 0) (
       WHEN (V "bi" >? 0) (
         ("$v" ::= 58 ;;
          "$a" ::= V "buf" + V "i" ;;
          ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "i" ::= V "i" + 1 ;;
         WHEN (V "cap" <=? V "i") (
           (G "ret_block_to_text" ::= 0 ;;
            G "ret_block_to_text$b" ::= 0 ;;
            G "ret_block_to_text$e" ::= 0) ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) ;;
       IF (BV.band 32 (V "bv") 61440 ==? 0) (
         "zf" ::= 1) (
         ("h" ::= BV.lshr 32 (BV.band 32 (V "bv") 61440) 12 ;;
          IF (V "h" <? 10) ("x" ::= 48 + V "h") ("x" ::= 65 + V "h" - 10) ;;
          ("$v" ::= V "x" ;;
           "$a" ::= V "buf" + V "i" ;;
           ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "i" ::= V "i" + 1 ;;
          WHEN (V "cap" <=? V "i") (
            (G "ret_block_to_text" ::= 0 ;;
             G "ret_block_to_text$b" ::= 0 ;;
             G "ret_block_to_text$e" ::= 0) ;;
            G "stk_top" ::= V "$sp" ;;
            RET)) ;;
         "zf" ::= 0) ;;
       IF (BV.band 32 (V "bv") 3840 ==? 0 &&? V "zf" !=? 0) (
         SKIP) (
         ("h" ::= BV.lshr 32 (BV.band 32 (V "bv") 3840) 8 ;;
          IF (V "h" <? 10) ("x" ::= 48 + V "h") ("x" ::= 65 + V "h" - 10) ;;
          ("$v" ::= V "x" ;;
           "$a" ::= V "buf" + V "i" ;;
           ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "i" ::= V "i" + 1 ;;
          WHEN (V "cap" <=? V "i") (
            (G "ret_block_to_text" ::= 0 ;;
             G "ret_block_to_text$b" ::= 0 ;;
             G "ret_block_to_text$e" ::= 0) ;;
            G "stk_top" ::= V "$sp" ;;
            RET)) ;;
         "zf" ::= 0) ;;
       IF (BV.band 32 (V "bv") 240 ==? 0 &&? V "zf" !=? 0) (
         SKIP) (
         ("h" ::= BV.lshr 32 (BV.band 32 (V "bv") 240) 4 ;;
          IF (V "h" <? 10) ("x" ::= 48 + V "h") ("x" ::= 65 + V "h" - 10) ;;
          ("$v" ::= V "x" ;;
           "$a" ::= V "buf" + V "i" ;;
           ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "i" ::= V "i" + 1 ;;
          WHEN (V "cap" <=? V "i") (
            (G "ret_block_to_text" ::= 0 ;;
             G "ret_block_to_text$b" ::= 0 ;;
             G "ret_block_to_text$e" ::= 0) ;;
            G "stk_top" ::= V "$sp" ;;
            RET)) ;;
         "zf" ::= 0) ;;
       "h" ::= BV.band 32 (V "bv") 15 ;;
       IF (V "h" <? 10) ("x" ::= 48 + V "h") ("x" ::= 65 + V "h" - 10) ;;
       ("$v" ::= V "x" ;;
        "$a" ::= V "buf" + V "i" ;;
        ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "i" ::= V "i" + 1 ;;
       WHEN (V "cap" <=? V "i") (
         (G "ret_block_to_text" ::= 0 ;;
          G "ret_block_to_text$b" ::= 0 ;;
          G "ret_block_to_text$e" ::= 0) ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     WHEN (V "go" ==? 1) ("bi" ::= BV.add 32 (V "bi") 1)) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "buf" + V "i" ;;
    ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   (G "ret_block_to_text" ::= V "buf" + 0 ;;
    G "ret_block_to_text$b" ::= V "buf$b" ;;
    G "ret_block_to_text$e" ::= V "buf$e") ;;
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

/-- A writer of a 128-bit value in colon-separated hexadecimal text,
`block_to_text(a, buf, cap)`: the value is the first sixteen input bytes,
in a fresh 16-byte object; the output buffer is a fresh object of `cap`
bytes, `cap` the seventeenth input byte, and the call is told its length.
A shorter input makes no call.

* The value `a` is a structure holding one array field of four 32-bit words
 (offset 0, 16 bytes); the accesses at computed indices go through `NARROW`.
* A value whose first two words are zero and whose third is `0xFFFF0000`
 (as stored) is written as the 8-byte text constant `g_prefix` (seven
 characters and the NUL, a global object built by the harness) followed by
 the dotted text of its last word at `buf + 7`, told
 `cap - 8 + 1` bytes (computed in 64-bit unsigned arithmetic, then
 converted to `int`); NULL when `cap < 8` or when the dotted text does not
 fit.
* Otherwise the eight 16-bit groups (each read from its word and
 byte-swapped) are written as up to four upper-case hexadecimal digits
 without leading zeros, separated by colons; the first run of at least two
 zero groups is written as an empty group (`ebf`: 0 before it, 1 inside, 2
 after). Each character is stored at `buf[i++]`, then `i >= cap` returns
 NULL; at the end `buf[i] = 0` and `buf` is returned. The C's `continue`
 sets `skip` (the loop step still runs), its `break` clears `go` (it does
 not). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_flip32" : GVar), ("ret_text_to_word" : GVar), ("ret_word_to_text" : GVar), ("ret_word_to_text$b" : GVar), ("ret_word_to_text$e" : GVar), ("h_short" : GVar), ("h_cap" : GVar), ("h_obj" : GVar), ("h_obj$b" : GVar), ("h_obj$e" : GVar), ("h_buf" : GVar), ("h_buf$b" : GVar), ("h_buf$e" : GVar), ("h_res" : GVar), ("h_res$b" : GVar), ("h_res$e" : GVar), ("ret_block_to_text" : GVar), ("ret_block_to_text$b" : GVar), ("ret_block_to_text$e" : GVar), ("g_prefix" : GVar), ("g_prefix$b" : GVar), ("g_prefix$e" : GVar)]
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
    (("block_to_text", proc ["a", "a$b", "a$e", "buf", "buf$b", "buf$e", "cap"] [("bi" : Var), ("bv" : Var), ("nv" : Var), ("i" : Var), ("zf" : Var), ("ebf" : Var), ("t" : Var), ("h" : Var), ("x" : Var), ("bl4" : Var), ("go" : Var), ("skip" : Var), ("m" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("w4" : Var), ("w4$b" : Var), ("w4$e" : Var), ("b4" : Var), ("b4$b" : Var), ("b4$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] block_to_textBody) : PName × Proc),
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

end LHL.Bench.Memsafe.T465
