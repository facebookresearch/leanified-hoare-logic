/-
  memsafe benchmark `memsafe_4592`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T4592Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T4592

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
  IF (G "$n" <? 5) (
    G "h_short" ::= 1) (
    CALL "mk_ctx" [] ;;
    (G "h_c" ::= G "ret_mk_ctx" + 0 ;;
     G "h_c$b" ::= G "ret_mk_ctx$b" ;;
     G "h_c$e" ::= G "ret_mk_ctx$e") ;;
    CALL "malloc" [4] ;;
    (G "h_s" ::= G "ret_malloc" + 0 ;;
     G "h_s$b" ::= G "ret_malloc$b" ;;
     G "h_s$e" ::= G "ret_malloc$e") ;;
    IF (G "h_c" ==? 0 ||? G "h_s" ==? 0) (
      G "h_nomem" ::= 1) (
      CALL "memcpy" [G "h_s" + 0, G "h_s$b", G "h_s$e", G "$in" + 1, G "$in$b", G "$in$e", 4] ;;
      ("$a" ::= G "$in" + 0 ;;
       ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_t" ::= V "x" % 8 ;;
      WHEN ((G "$n" - 5) / 5 <? G "h_t") (G "h_t" ::= (G "$n" - 5) / 5) ;;
      WHEN (G "h_t" >? 0) (
        CALL "malloc" [5 * G "h_t"] ;;
        (G "h_d" ::= G "ret_malloc" + 0 ;;
         G "h_d$b" ::= G "ret_malloc$b" ;;
         G "h_d$e" ::= G "ret_malloc$e") ;;
        IF (G "h_d" ==? 0) (
          G "h_nomem" ::= 1) (
          CALL "memcpy" [G "h_d" + 0, G "h_d$b", G "h_d$e", G "$in" + 5, G "$in$b", G "$in$e", 5 * G "h_t"] ;;
          "$v" ::= G "h_d" ;;
          "$a" ::= G "h_c" + 1024 ;;
          ASSERT (G "h_c$b" <=? G "h_c" + 1024 &&? G "h_c" + 1024 + 8 <=? G "h_c$e") ;;
          "mbase"⟦V "$a"⟧ ::= G "h_d$b" ;;
          "mend"⟦V "$a"⟧ ::= G "h_d$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP)) ;;
      WHEN (G "h_nomem" ==? 0) (
        ("$v" ::= G "h_t" ;;
         "$a" ::= G "h_c" + 1020 ;;
         ASSERT (G "h_c$b" <=? G "h_c" + 1020 &&? G "h_c" + 1020 + 4 <=? G "h_c$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        CALL "code_choice" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_s" + 0, G "h_s$b", G "h_s$e"] ;;
        G "h_r" ::= G "ret_code_choice" ;;
        ("$a" ::= G "$in" + 1 ;;
         ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= G "$in" + 2 ;;
         ASSERT (G "$in$b" <=? G "$in" + 2 &&? G "$in" + 2 + 1 <=? G "$in$e") ;;
         "b" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= G "$in" + 3 ;;
         ASSERT (G "$in$b" <=? G "$in" + 3 &&? G "$in" + 3 + 1 <=? G "$in$e") ;;
         "d" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= G "$in" + 4 ;;
         ASSERT (G "$in$b" <=? G "$in" + 4 &&? G "$in" + 4 + 1 <=? G "$in$e") ;;
         "e" ::= A "mem" (V "$a") + 256 * 0) ;;
        CALL "code_choice_num" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "a" * 16777216 + V "b" * 65536 + V "d" * 256 + V "e"] ;;
        G "h_r2" ::= G "ret_code_choice_num")))

def code_choiceBody : Cmd :=
  WHEN (V "c" ==? 0 ||? V "nm" ==? 0) (
    G "ret_code_choice" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "c" + 1020 ;;
   ASSERT (V "c$b" <=? V "c" + 1020 &&? V "c" + 1020 + 4 <=? V "c$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "k" ==? 0) (
    G "ret_code_choice" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "c" + 1024 ;;
   ASSERT (V "c$b" <=? V "c" + 1024 &&? V "c" + 1024 + 8 <=? V "c$e") ;;
   "pe" ::= A "mem" (V "$a") ;;
   "pe$b" ::= A "mbase" (V "$a") ;;
   "pe$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "c" + 1020 ;;
   ASSERT (V "c$b" <=? V "c" + 1020 &&? V "c" + 1020 + 4 <=? V "c$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("p" ::= V "pe" + BV.mul 32 (V "k") 5 ;;
   "p$b" ::= V "pe$b" ;;
   "p$e" ::= V "pe$e") ;;
  ("p" ::= V "p" + -5 ;;
   "p$b" ::= V "p$b" ;;
   "p$e" ::= V "p$e") ;;
  CALL "memcmp" [V "nm" + 0, V "nm$b", V "nm$e", V "p" + 0, V "p$b", V "p$e", 4] ;;
  WHEN (G "ret_memcmp" ==? 0) (
    ("$a" ::= V "p" + 4 ;;
     ASSERT (V "p$b" <=? V "p" + 4 &&? V "p" + 4 + 1 <=? V "p$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "ret_code_choice" ::= V "x" ;;
    RET) ;;
  WHILE (V "pe" <? V "p") (
    ("p" ::= V "p" + -5 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    CALL "memcmp" [V "nm" + 0, V "nm$b", V "nm$e", V "p" + 0, V "p$b", V "p$e", 4] ;;
    WHEN (G "ret_memcmp" ==? 0) (
      ("$a" ::= V "p" + 4 ;;
       ASSERT (V "p$b" <=? V "p" + 4 &&? V "p" + 4 + 1 <=? V "p$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "ret_code_choice" ::= V "x" ;;
      RET)) ;;
  G "ret_code_choice" ::= 0 ;;
  RET

def code_choice_numBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [5] ;;
   ("s" ::= G "ret_alloca" + 0 ;;
    "s$b" ::= G "ret_alloca$b" ;;
    "s$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= BV.band 32 (BV.lshr 32 (V "code") 24) 255 ;;
    "$a" ::= V "s" + 0 ;;
    ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= BV.band 32 (BV.lshr 32 (V "code") 16) 255 ;;
    "$a" ::= V "s" + 1 ;;
    ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= BV.band 32 (BV.lshr 32 (V "code") 8) 255 ;;
    "$a" ::= V "s" + 2 ;;
    ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= BV.band 32 (V "code") 255 ;;
    "$a" ::= V "s" + 3 ;;
    ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "s" + 4 ;;
    ASSERT (V "s$b" <=? V "s" + 4 &&? V "s" + 4 + 1 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "code_choice" [V "c" + 0, V "c$b", V "c$e", V "s" + 0, V "s$b", V "s$e"] ;;
   G "ret_code_choice_num" ::= G "ret_code_choice" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

/-- Looking a 4-byte chunk code up in the context's list of handling choices
(`code_choice`, by bytes; `code_choice_num`, by the code's 32-bit value): the
list is 5-byte entries, a code then its choice, searched from the end; 0 when
absent. The harness: a context whose list (offset
1024, its count at 1020) is the `min(in[0] % 8, (n - 5) / 5)` whole entries
after the first 5 input bytes (NULL when none), the code `in[1..4]` (a fresh
4-byte copy, and its big-endian value). Both results are printed. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_cat_cap" : GVar), ("ret_num_str" : GVar), ("ret_num_str$b" : GVar), ("ret_num_str$e" : GVar), ("g_dig" : GVar), ("g_dig$b" : GVar), ("g_dig$e" : GVar), ("g_par" : GVar), ("g_par$b" : GVar), ("g_par$e" : GVar), ("ret_mk_str" : GVar), ("ret_mk_str$b" : GVar), ("ret_mk_str$e" : GVar), ("ret_mk_stars" : GVar), ("ret_mk_stars$b" : GVar), ("ret_mk_stars$e" : GVar), ("ret_mk_ctx" : GVar), ("ret_mk_ctx$b" : GVar), ("ret_mk_ctx$e" : GVar), ("ret_mk_t8" : GVar), ("ret_mk_t8$b" : GVar), ("ret_mk_t8$e" : GVar), ("ret_mk_t16" : GVar), ("ret_mk_t16$b" : GVar), ("ret_mk_t16$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_ta" : GVar), ("h_ta$b" : GVar), ("h_ta$e" : GVar), ("h_tb" : GVar), ("h_tb$b" : GVar), ("h_tb$e" : GVar), ("h_tc" : GVar), ("h_tc$b" : GVar), ("h_tc$e" : GVar), ("h_td" : GVar), ("h_td$b" : GVar), ("h_td$e" : GVar), ("h_te" : GVar), ("h_te$b" : GVar), ("h_te$e" : GVar), ("h_tf" : GVar), ("h_tf$b" : GVar), ("h_tf$e" : GVar), ("h_sh" : GVar), ("g_jmp" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("h_r2" : GVar), ("h_t" : GVar), ("ret_code_choice" : GVar), ("ret_code_choice_num" : GVar)]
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
    ("main", proc [] ["x", "a", "b", "d", "e", "$a", "$v"] mainBody),
    ("code_choice", proc ["c", "c$b", "c$e", "nm", "nm$b", "nm$e"] ["p", "p$b", "p$e", "pe", "pe$b", "pe$e", "k", "x", "$a", "$v"] code_choiceBody),
    ("code_choice_num", proc ["c", "c$b", "c$e", "code"] ["s", "s$b", "s$e", "$a", "$v", "$sp"] code_choice_numBody),
    ("mk_ctx", proc [] ["c", "c$b", "c$e", "f", "f$b", "f$e", "$a", "$v"] mk_ctxBody)]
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

end LHL.Bench.Memsafe.T4592
