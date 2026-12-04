/-
  memsafe benchmark `memsafe_174`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T174Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T174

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
  "$sp" ::= G "stk_top" ;;
  ((G "$in" ::= 1 ;;
    G "$in$b" ::= 1 ;;
    G "$in$e" ::= 1 + G "$n" ;;
    G "heap_top" ::= (1 + G "$n" + 16) / 16 * 16 ;;
    G "stk_top" ::= G "mem_cap") ;;
   IF (G "$n" <? 1) (
     G "h_short" ::= 1) (
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     G "h_s" ::= V "x" % 4 ;;
     WHEN (G "$n" - 1 <? G "h_s") (G "h_s" ::= G "$n" - 1) ;;
     G "h_k" ::= G "$n" - 1 - G "h_s" ;;
     CALL "make_text" [G "$in" + 1, G "$in$b", G "$in$e", G "h_s"] ;;
     (G "h_sep" ::= G "ret_make_text" + 0 ;;
      G "h_sep$b" ::= G "ret_make_text$b" ;;
      G "h_sep$e" ::= G "ret_make_text$e") ;;
     CALL "make_text" [G "$in" + (1 + G "h_s"), G "$in$b", G "$in$e", G "h_k"] ;;
     (G "h_str" ::= G "ret_make_text" + 0 ;;
      G "h_str$b" ::= G "ret_make_text$b" ;;
      G "h_str$e" ::= G "ret_make_text$e") ;;
     CALL "malloc" [BV.mul 64 (BV.add 64 (G "h_k") 1) 8] ;;
     (G "h_offs" ::= G "ret_malloc" + 0 ;;
      G "h_offs$b" ::= G "ret_malloc$b" ;;
      G "h_offs$e" ::= G "ret_malloc$e") ;;
     IF (G "h_sep" ==? 0 ||? G "h_str" ==? 0 ||? G "h_offs" ==? 0) (
       G "h_nomem" ::= 1) (
       G "h_cnt" ::= 0 ;;
       CALL "alloca" [8] ;;
       (G "h_save" ::= G "ret_alloca" + 0 ;;
        G "h_save$b" ::= G "ret_alloca$b" ;;
        G "h_save$e" ::= G "ret_alloca$e") ;;
       CALL "next_token" [G "h_str" + 0, G "h_str$b", G "h_str$e", G "h_sep" + 0, G "h_sep$b", G "h_sep$e", G "h_save" + 0, G "h_save$b", G "h_save$e"] ;;
       (G "h_tok" ::= G "ret_next_token" + 0 ;;
        G "h_tok$b" ::= G "ret_next_token$b" ;;
        G "h_tok$e" ::= G "ret_next_token$e") ;;
       WHILE (G "h_tok" !=? 0) (
         ("$v" ::= BV.cast 64 (G "h_tok" - G "h_str") ;;
          "$a" ::= G "h_offs" + 8 * G "h_cnt" ;;
          ASSERT (G "h_offs$b" <=? G "h_offs" + 8 * G "h_cnt" &&? G "h_offs" + 8 * G "h_cnt" + 8 <=? G "h_offs$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
          "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
          "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
          "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
          SKIP) ;;
         G "h_cnt" ::= BV.add 64 (G "h_cnt") 1 ;;
         CALL "next_token" [0, 0, 0, G "h_sep" + 0, G "h_sep$b", G "h_sep$e", G "h_save" + 0, G "h_save$b", G "h_save$e"] ;;
         G "h_tok" ::= G "ret_next_token" + 0 ;;
         G "h_tok$b" ::= G "ret_next_token$b" ;;
         G "h_tok$e" ::= G "ret_next_token$e")))) ;;
  G "stk_top" ::= V "$sp"

def next_tokenBody : Cmd :=
  WHEN (V "s" ==? 0) (
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
     "s" ::= A "mem" (V "$a") ;;
     "s$b" ::= A "mbase" (V "$a") ;;
     "s$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "s" ==? 0) (
      (G "ret_next_token" ::= 0 ;;
       G "ret_next_token$b" ::= 0 ;;
       G "ret_next_token$e" ::= 0) ;;
      RET)) ;;
  CALL "span_of" [V "s" + 0, V "s$b", V "s$e", V "sep" + 0, V "sep$b", V "sep$e"] ;;
  ("s" ::= V "s" + G "ret_span_of" ;;
   "s$b" ::= V "s$b" ;;
   "s$e" ::= V "s$e") ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) (
    ("q" ::= 0 ;;
     "q$b" ::= 0 ;;
     "q$e" ::= 0) ;;
    ("$v" ::= V "q" ;;
     "$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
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
    (G "ret_next_token" ::= V "q" + 0 ;;
     G "ret_next_token$b" ::= V "q$b" ;;
     G "ret_next_token$e" ::= V "q$e") ;;
    RET) ;;
  CALL "span_not_of" [V "s" + 0, V "s$b", V "s$e", V "sep" + 0, V "sep$b", V "sep$e"] ;;
  ("q" ::= V "s" + G "ret_span_not_of" ;;
   "q$b" ::= V "s$b" ;;
   "q$e" ::= V "s$e") ;;
  ("$v" ::= V "q" ;;
   "$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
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
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
   "q" ::= A "mem" (V "$a") ;;
   "q$b" ::= A "mbase" (V "$a") ;;
   "q$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "x" !=? 0) (
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "q" + 0 ;;
     ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("q" ::= V "q" + 1 ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    "$v" ::= V "q" ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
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
    ("q" ::= 0 ;;
     "q$b" ::= 0 ;;
     "q$e" ::= 0) ;;
    "$v" ::= V "q" ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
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
  (G "ret_next_token" ::= V "s" + 0 ;;
   G "ret_next_token$b" ::= V "s$b" ;;
   G "ret_next_token$e" ::= V "s$e") ;;
  RET

def span_ofBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("a" ::= V "s" + 0 ;;
    "a$b" ::= V "s$b" ;;
    "a$e" ::= V "s$e") ;;
   (CALL "alloca" [32] ;;
    "bs" ::= G "ret_alloca" + 0 ;;
    "bs$b" ::= G "ret_alloca$b" ;;
    "bs$e" ::= G "ret_alloca$e") ;;
   (("$v" ::= 0 ;;
     "$a" ::= V "bs" + 0 ;;
     ASSERT (V "bs$b" <=? V "bs" + 0 &&? V "bs" + 0 + 8 <=? V "bs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "bs" + 8 ;;
     ASSERT (V "bs$b" <=? V "bs" + 8 &&? V "bs" + 8 + 8 <=? V "bs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "bs" + 16 ;;
     ASSERT (V "bs$b" <=? V "bs" + 16 &&? V "bs" + 16 + 8 <=? V "bs$e") ;;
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
    "$a" ::= V "bs" + 24 ;;
    ASSERT (V "bs$b" <=? V "bs" + 24 &&? V "bs" + 24 + 8 <=? V "bs$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$a" ::= V "c" + 0 ;;
    ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 1 <=? V "c$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "x" ==? 0) (
     G "ret_span_of" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "c" + 1 ;;
    ASSERT (V "c$b" <=? V "c" + 1 &&? V "c" + 1 + 1 <=? V "c$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "x" ==? 0) (
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       ("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$a" ::= V "c" + 0 ;;
        ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 1 <=? V "c$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "x" ==? V "y") (
         "s" ::= V "s" + 1 ;;
         "s$b" ::= V "s$b" ;;
         "s$e" ::= V "s$e") (
         "go" ::= 0)) ;;
     G "ret_span_of" ::= BV.cast 64 (V "s" - V "a") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "c" + 0 ;;
      ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 1 <=? V "c$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 0) (
       "go" ::= 0) (
       ("$a" ::= V "c" + 0 ;;
        ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 1 <=? V "c$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       (("$a" ::= V "bs" + 8 * (V "x" / 64) ;;
         ASSERT (V "bs$b" <=? V "bs" + 8 * (V "x" / 64) &&? V "bs" + 8 * (V "x" / 64) + 8 <=? V "bs$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "$v" ::= BV.bor 64 (V "w") (BV.shl 64 1 (V "x" % 64)) ;;
        "$a" ::= V "bs" + 8 * (V "x" / 64) ;;
        ASSERT (V "bs$b" <=? V "bs" + 8 * (V "x" / 64) &&? V "bs" + 8 * (V "x" / 64) + 8 <=? V "bs$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
       "c" ::= V "c" + 1 ;;
       "c$b" ::= V "c$b" ;;
       "c$e" ::= V "c$e")) ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 0) (
       "go" ::= 0) (
       ("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       (("$a" ::= V "bs" + 8 * (V "x" / 64) ;;
         ASSERT (V "bs$b" <=? V "bs" + 8 * (V "x" / 64) &&? V "bs" + 8 * (V "x" / 64) + 8 <=? V "bs$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "t" ::= BV.band 64 (V "w") (BV.shl 64 1 (V "x" % 64))) ;;
       IF (V "t" ==? 0) (
         "go" ::= 0) (
         "s" ::= V "s" + 1 ;;
         "s$b" ::= V "s$b" ;;
         "s$e" ::= V "s$e"))) ;;
   G "ret_span_of" ::= BV.cast 64 (V "s" - V "a") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def span_not_ofBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("a" ::= V "s" + 0 ;;
    "a$b" ::= V "s$b" ;;
    "a$e" ::= V "s$e") ;;
   (CALL "alloca" [32] ;;
    "bs" ::= G "ret_alloca" + 0 ;;
    "bs$b" ::= G "ret_alloca$b" ;;
    "bs$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "c" + 0 ;;
    ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 1 <=? V "c$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "x" ==? 0) (
     "few" ::= 1) (
     ("$a" ::= V "c" + 1 ;;
      ASSERT (V "c$b" <=? V "c" + 1 &&? V "c" + 1 + 1 <=? V "c$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 0) ("few" ::= 1) ("few" ::= 0)) ;;
   WHEN (V "few" ==? 1) (
     ("$a" ::= V "c" + 0 ;;
      ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 1 <=? V "c$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "char_or_end" [V "s" + 0, V "s$b", V "s$e", V "x"] ;;
     G "ret_span_not_of" ::= BV.cast 64 (G "ret_char_or_end" - V "a") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "memset" [V "bs" + 0, V "bs$b", V "bs$e", 0, 32] ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "c" + 0 ;;
      ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 1 <=? V "c$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 0) (
       "go" ::= 0) (
       ("$a" ::= V "c" + 0 ;;
        ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 1 <=? V "c$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       (("$a" ::= V "bs" + 8 * (V "x" / 64) ;;
         ASSERT (V "bs$b" <=? V "bs" + 8 * (V "x" / 64) &&? V "bs" + 8 * (V "x" / 64) + 8 <=? V "bs$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "$v" ::= BV.bor 64 (V "w") (BV.shl 64 1 (V "x" % 64)) ;;
        "$a" ::= V "bs" + 8 * (V "x" / 64) ;;
        ASSERT (V "bs$b" <=? V "bs" + 8 * (V "x" / 64) &&? V "bs" + 8 * (V "x" / 64) + 8 <=? V "bs$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
       "c" ::= V "c" + 1 ;;
       "c$b" ::= V "c$b" ;;
       "c$e" ::= V "c$e")) ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 0) (
       "go" ::= 0) (
       ("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       (("$a" ::= V "bs" + 8 * (V "x" / 64) ;;
         ASSERT (V "bs$b" <=? V "bs" + 8 * (V "x" / 64) &&? V "bs" + 8 * (V "x" / 64) + 8 <=? V "bs$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "t" ::= BV.band 64 (V "w") (BV.shl 64 1 (V "x" % 64))) ;;
       IF (V "t" !=? 0) (
         "go" ::= 0) (
         "s" ::= V "s" + 1 ;;
         "s$b" ::= V "s$b" ;;
         "s$e" ::= V "s$e"))) ;;
   G "ret_span_not_of" ::= BV.cast 64 (V "s" - V "a") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def char_or_endBody : Cmd :=
  "c" ::= BV.cast 8 (V "c") ;;
  WHEN (V "c" ==? 0) (
    CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
    ("s" ::= V "s" + G "ret_strlen" ;;
     "s$b" ::= V "s$b" ;;
     "s$e" ::= V "s$e") ;;
    (G "ret_char_or_end" ::= V "s" + 0 ;;
     G "ret_char_or_end$b" ::= V "s$b" ;;
     G "ret_char_or_end$e" ::= V "s$e") ;;
    RET) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? 0) (
      "go" ::= 0) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "x" ==? V "c") (
        "go" ::= 0) (
        "s" ::= V "s" + 1 ;;
        "s$b" ::= V "s$b" ;;
        "s$e" ::= V "s$e"))) ;;
  (G "ret_char_or_end" ::= V "s" + 0 ;;
   G "ret_char_or_end$b" ::= V "s$b" ;;
   G "ret_char_or_end$e" ::= V "s$e") ;;
  RET

def make_textBody : Cmd :=
  CALL "malloc" [BV.add 64 (V "k") 1] ;;
  ("t" ::= G "ret_malloc" + 0 ;;
   "t$b" ::= G "ret_malloc$b" ;;
   "t$e" ::= G "ret_malloc$e") ;;
  WHEN (V "t" ==? 0) (
    (G "ret_make_text" ::= 0 ;;
     G "ret_make_text$b" ::= 0 ;;
     G "ret_make_text$e" ::= 0) ;;
    RET) ;;
  CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "p" + 0, V "p$b", V "p$e", V "k"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "t" + V "k" ;;
   ASSERT (V "t$b" <=? V "t" + V "k" &&? V "t" + V "k" + 1 <=? V "t$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_make_text" ::= V "t" + 0 ;;
   G "ret_make_text$b" ::= V "t$b" ;;
   G "ret_make_text$e" ::= V "t$e") ;;
  RET

/-- Splitting a string into tokens with a resumable tokenizer whose position is
kept by the caller. The harness: `s = in[0] % 4` (at most `n - 1`); the
separators are `make_text` of the next `s` input bytes, the string
`make_text` of the remaining `k`; an array of `k + 1` 64-bit offsets (checked
for NULL with the two strings). The first call passes the string, the next
ones NULL, until a call returns NULL; each token's offset in the string is
recorded. The saved position is a local whose address is passed, a stack
object of 8 bytes. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_next_token" : GVar), ("ret_next_token$b" : GVar), ("ret_next_token$e" : GVar), ("ret_char_or_end" : GVar), ("ret_char_or_end$b" : GVar), ("ret_char_or_end$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("ret_span_of" : GVar), ("ret_span_not_of" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_s" : GVar), ("h_k" : GVar), ("h_cnt" : GVar), ("h_sep" : GVar), ("h_sep$b" : GVar), ("h_sep$e" : GVar), ("h_str" : GVar), ("h_str$b" : GVar), ("h_str$e" : GVar), ("h_offs" : GVar), ("h_offs$b" : GVar), ("h_offs$e" : GVar), ("h_save" : GVar), ("h_save$b" : GVar), ("h_save$e" : GVar), ("h_tok" : GVar), ("h_tok$b" : GVar), ("h_tok$e" : GVar)]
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
    (("main", proc [] ["x", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("next_token", proc ["s", "s$b", "s$e", "sep", "sep$b", "sep$e", "p", "p$b", "p$e"] ["q", "q$b", "q$e", "x", "$a", "$v"] next_tokenBody) : PName × Proc),
    (("span_of", proc ["s", "s$b", "s$e", "c", "c$b", "c$e"] ["a", "a$b", "a$e", "bs", "bs$b", "bs$e", "x", "y", "t", "w", "go", "$a", "$v", "$sp"] span_ofBody) : PName × Proc),
    (("span_not_of", proc ["s", "s$b", "s$e", "c", "c$b", "c$e"] ["a", "a$b", "a$e", "bs", "bs$b", "bs$e", "x", "t", "w", "go", "few", "$a", "$v", "$sp"] span_not_ofBody) : PName × Proc),
    (("char_or_end", proc ["s", "s$b", "s$e", "c"] ["x", "go", "$a", "$v"] char_or_endBody) : PName × Proc),
    (("make_text", proc ["p", "p$b", "p$e", "k"] ["t", "t$b", "t$e", "$a", "$v"] make_textBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T174
