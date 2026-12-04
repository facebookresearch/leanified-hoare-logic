/-
  memsafe benchmark `memsafe_278`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T278Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T278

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
   CALL "pad_copy" [G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
   (G "h_hdr" ::= G "ret_pad_copy" + 0 ;;
    G "h_hdr$b" ::= G "ret_pad_copy$b" ;;
    G "h_hdr$e" ::= G "ret_pad_copy$e") ;;
   CALL "alloca" [8] ;;
   (G "h_curp" ::= G "ret_alloca" + 0 ;;
    G "h_curp$b" ::= G "ret_alloca$b" ;;
    G "h_curp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= G "h_hdr" ;;
    "$a" ::= G "h_curp" + 0 ;;
    ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "h_hdr$b" ;;
    "mend"⟦V "$a"⟧ ::= G "h_hdr$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   CALL "malloc" [16] ;;
   (G "h_val" ::= G "ret_malloc" + 0 ;;
    G "h_val$b" ::= G "ret_malloc$b" ;;
    G "h_val$e" ::= G "ret_malloc$e") ;;
   ("$a" ::= G "h_curp" + 0 ;;
    ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
    G "h_cur" ::= A "mem" (V "$a") ;;
    G "h_cur$b" ::= A "mbase" (V "$a") ;;
    G "h_cur$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= G "h_cur" + 0 ;;
    ASSERT (G "h_cur$b" <=? G "h_cur" + 0 &&? G "h_cur" + 0 + 1 <=? G "h_cur$e") ;;
    G "h_x" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (G "h_x" ==? 116) (
     (("$a" ::= G "h_curp" + 0 ;;
       ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
       G "h_cur" ::= A "mem" (V "$a") ;;
       G "h_cur$b" ::= A "mbase" (V "$a") ;;
       G "h_cur$e" ::= A "mend" (V "$a")) ;;
      CALL "lit_true" [G "h_cur" + 0, G "h_cur$b", G "h_cur$e", G "h_curp" + 0, G "h_curp$b", G "h_curp$e", G "h_val" + 0, G "h_val$b", G "h_val$e"]) ;;
     G "h_ok" ::= G "ret_lit_true") (
     ("$a" ::= G "h_curp" + 0 ;;
      ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
      G "h_cur" ::= A "mem" (V "$a") ;;
      G "h_cur$b" ::= A "mbase" (V "$a") ;;
      G "h_cur$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= G "h_cur" + 0 ;;
      ASSERT (G "h_cur$b" <=? G "h_cur" + 0 &&? G "h_cur" + 0 + 1 <=? G "h_cur$e") ;;
      G "h_x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (G "h_x" ==? 102) (
       (("$a" ::= G "h_curp" + 0 ;;
         ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
         G "h_cur" ::= A "mem" (V "$a") ;;
         G "h_cur$b" ::= A "mbase" (V "$a") ;;
         G "h_cur$e" ::= A "mend" (V "$a")) ;;
        CALL "lit_false" [G "h_cur" + 0, G "h_cur$b", G "h_cur$e", G "h_curp" + 0, G "h_curp$b", G "h_curp$e", G "h_val" + 0, G "h_val$b", G "h_val$e"]) ;;
       G "h_ok" ::= G "ret_lit_false") (
       ("$a" ::= G "h_curp" + 0 ;;
        ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
        G "h_cur" ::= A "mem" (V "$a") ;;
        G "h_cur$b" ::= A "mbase" (V "$a") ;;
        G "h_cur$e" ::= A "mend" (V "$a")) ;;
       ("$a" ::= G "h_cur" + 0 ;;
        ASSERT (G "h_cur$b" <=? G "h_cur" + 0 &&? G "h_cur" + 0 + 1 <=? G "h_cur$e") ;;
        G "h_x" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (G "h_x" ==? 110) (
         (("$a" ::= G "h_curp" + 0 ;;
           ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
           G "h_cur" ::= A "mem" (V "$a") ;;
           G "h_cur$b" ::= A "mbase" (V "$a") ;;
           G "h_cur$e" ::= A "mend" (V "$a")) ;;
          CALL "lit_null" [G "h_cur" + 0, G "h_cur$b", G "h_cur$e", G "h_curp" + 0, G "h_curp$b", G "h_curp$e", G "h_val" + 0, G "h_val$b", G "h_val$e"]) ;;
         G "h_ok" ::= G "ret_lit_null" ;;
         WHEN (G "h_ok" ==? 0) (
           (("$a" ::= G "h_curp" + 0 ;;
             ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
             G "h_cur" ::= A "mem" (V "$a") ;;
             G "h_cur$b" ::= A "mbase" (V "$a") ;;
             G "h_cur$e" ::= A "mend" (V "$a")) ;;
            CALL "word_nan" [0, G "h_cur" + 0, G "h_cur$b", G "h_cur$e", G "h_curp" + 0, G "h_curp$b", G "h_curp$e", G "h_val" + 0, G "h_val$b", G "h_val$e"]) ;;
           G "h_ok" ::= G "ret_word_nan")) (
         (("$a" ::= G "h_curp" + 0 ;;
           ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
           G "h_cur" ::= A "mem" (V "$a") ;;
           G "h_cur$b" ::= A "mbase" (V "$a") ;;
           G "h_cur$e" ::= A "mend" (V "$a")) ;;
          CALL "word_special" [0, G "h_cur" + 0, G "h_cur$b", G "h_cur$e", G "h_curp" + 0, G "h_curp$b", G "h_curp$e", G "h_val" + 0, G "h_val$b", G "h_val$e"]) ;;
         G "h_ok" ::= G "ret_word_special"))) ;;
   ("$a" ::= G "h_curp" + 0 ;;
    ASSERT (G "h_curp$b" <=? G "h_curp" + 0 &&? G "h_curp" + 0 + 8 <=? G "h_curp$e") ;;
    G "h_cur" ::= A "mem" (V "$a") ;;
    G "h_cur$b" ::= A "mbase" (V "$a") ;;
    G "h_cur$e" ::= A "mend" (V "$a")) ;;
   WHEN (G "h_ok" !=? 0) (
     ("$a" ::= G "h_val" + 0 ;;
      ASSERT (G "h_val$b" <=? G "h_val" + 0 &&? G "h_val" + 0 + 8 <=? G "h_val$e") ;;
      G "h_tag" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     IF (BV.band 64 (G "h_tag") 7 ==? 4) (
       "$a" ::= G "h_val" + 8 ;;
       ASSERT (G "h_val$b" <=? G "h_val" + 8 &&? G "h_val" + 8 + 8 <=? G "h_val$e") ;;
       G "h_u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) (
       G "h_u" ::= 0))) ;;
  G "stk_top" ::= V "$sp"

def lit_trueBody : Cmd :=
  ("$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 4 <=? V "cur$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "x" ==? 1702195828) (
    ("$v" ::= 11 ;;
     "$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("t" ::= V "cur" + 4 ;;
     "t$b" ::= V "cur$b" ;;
     "t$e" ::= V "cur$e") ;;
    ("$v" ::= V "t" ;;
     "$a" ::= V "endp" + 0 ;;
     ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
     "mend"⟦V "$a"⟧ ::= V "t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_lit_true" ::= 1 ;;
    RET) ;;
  G "ret_lit_true" ::= 0 ;;
  RET

def lit_falseBody : Cmd :=
  ("$a" ::= V "cur" + 1 ;;
   ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 4 <=? V "cur$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "x" ==? 1702063201) (
    ("$v" ::= 3 ;;
     "$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("t" ::= V "cur" + 5 ;;
     "t$b" ::= V "cur$b" ;;
     "t$e" ::= V "cur$e") ;;
    ("$v" ::= V "t" ;;
     "$a" ::= V "endp" + 0 ;;
     ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
     "mend"⟦V "$a"⟧ ::= V "t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_lit_false" ::= 1 ;;
    RET) ;;
  G "ret_lit_false" ::= 0 ;;
  RET

def lit_nullBody : Cmd :=
  ("$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 4 <=? V "cur$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "x" ==? 1819047278) (
    ("$v" ::= 2 ;;
     "$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("t" ::= V "cur" + 4 ;;
     "t$b" ::= V "cur$b" ;;
     "t$e" ::= V "cur$e") ;;
    ("$v" ::= V "t" ;;
     "$a" ::= V "endp" + 0 ;;
     ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
     "mend"⟦V "$a"⟧ ::= V "t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_lit_null" ::= 1 ;;
    RET) ;;
  G "ret_lit_null" ::= 0 ;;
  RET

def word_infBody : Cmd :=
  ((("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" ==? 73) (
      "ok" ::= 1) (
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 105) ("ok" ::= 1) ("ok" ::= 0))) ;;
   WHEN (V "ok" ==? 1) (
     (("$a" ::= V "cur" + 1 ;;
       ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 78) (
        "ok" ::= 1) (
        ("$a" ::= V "cur" + 1 ;;
         ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "c" ==? 110) ("ok" ::= 1) ("ok" ::= 0))) ;;
     WHEN (V "ok" ==? 1) (
       ("$a" ::= V "cur" + 2 ;;
        ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "c" ==? 70) (
         "ok" ::= 1) (
         ("$a" ::= V "cur" + 2 ;;
          ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "c" ==? 102) ("ok" ::= 1) ("ok" ::= 0))))) ;;
  WHEN (V "ok" ==? 1) (
    ((("$a" ::= V "cur" + 3 ;;
       ASSERT (V "cur$b" <=? V "cur" + 3 &&? V "cur" + 3 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 73) (
        "ok" ::= 1) (
        ("$a" ::= V "cur" + 3 ;;
         ASSERT (V "cur$b" <=? V "cur" + 3 &&? V "cur" + 3 + 1 <=? V "cur$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "c" ==? 105) ("ok" ::= 1) ("ok" ::= 0))) ;;
     WHEN (V "ok" ==? 1) (
       (("$a" ::= V "cur" + 4 ;;
         ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 1 <=? V "cur$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "c" ==? 78) (
          "ok" ::= 1) (
          ("$a" ::= V "cur" + 4 ;;
           ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 1 <=? V "cur$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "c" ==? 110) ("ok" ::= 1) ("ok" ::= 0))) ;;
       WHEN (V "ok" ==? 1) (
         (("$a" ::= V "cur" + 5 ;;
           ASSERT (V "cur$b" <=? V "cur" + 5 &&? V "cur" + 5 + 1 <=? V "cur$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "c" ==? 73) (
            "ok" ::= 1) (
            ("$a" ::= V "cur" + 5 ;;
             ASSERT (V "cur$b" <=? V "cur" + 5 &&? V "cur" + 5 + 1 <=? V "cur$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            IF (V "c" ==? 105) ("ok" ::= 1) ("ok" ::= 0))) ;;
         WHEN (V "ok" ==? 1) (
           (("$a" ::= V "cur" + 6 ;;
             ASSERT (V "cur$b" <=? V "cur" + 6 &&? V "cur" + 6 + 1 <=? V "cur$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            IF (V "c" ==? 84) (
              "ok" ::= 1) (
              ("$a" ::= V "cur" + 6 ;;
               ASSERT (V "cur$b" <=? V "cur" + 6 &&? V "cur" + 6 + 1 <=? V "cur$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              IF (V "c" ==? 116) ("ok" ::= 1) ("ok" ::= 0))) ;;
           WHEN (V "ok" ==? 1) (
             ("$a" ::= V "cur" + 7 ;;
              ASSERT (V "cur$b" <=? V "cur" + 7 &&? V "cur" + 7 + 1 <=? V "cur$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             IF (V "c" ==? 89) (
               "ok" ::= 1) (
               ("$a" ::= V "cur" + 7 ;;
                ASSERT (V "cur$b" <=? V "cur" + 7 &&? V "cur" + 7 + 1 <=? V "cur$e") ;;
                "c" ::= A "mem" (V "$a") + 256 * 0) ;;
               IF (V "c" ==? 121) ("ok" ::= 1) ("ok" ::= 0))))))) ;;
    IF (V "ok" ==? 1) (
      "t" ::= V "cur" + 8 ;;
      "t$b" ::= V "cur$b" ;;
      "t$e" ::= V "cur$e") (
      "t" ::= V "cur" + 3 ;;
      "t$b" ::= V "cur$b" ;;
      "t$e" ::= V "cur$e") ;;
    ("$v" ::= V "t" ;;
     "$a" ::= V "endp" + 0 ;;
     ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
     "mend"⟦V "$a"⟧ ::= V "t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= 20 ;;
     "$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= BV.bor 64 9218868437227405312 (BV.shl 64 (V "sign") 63) ;;
     "$a" ::= V "val" + 8 ;;
     ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    G "ret_word_inf" ::= 1 ;;
    RET) ;;
  G "ret_word_inf" ::= 0 ;;
  RET

def word_nanBody : Cmd :=
  ((("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" ==? 78) (
      "ok" ::= 1) (
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 110) ("ok" ::= 1) ("ok" ::= 0))) ;;
   WHEN (V "ok" ==? 1) (
     (("$a" ::= V "cur" + 1 ;;
       ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 65) (
        "ok" ::= 1) (
        ("$a" ::= V "cur" + 1 ;;
         ASSERT (V "cur$b" <=? V "cur" + 1 &&? V "cur" + 1 + 1 <=? V "cur$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "c" ==? 97) ("ok" ::= 1) ("ok" ::= 0))) ;;
     WHEN (V "ok" ==? 1) (
       ("$a" ::= V "cur" + 2 ;;
        ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "c" ==? 78) (
         "ok" ::= 1) (
         ("$a" ::= V "cur" + 2 ;;
          ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "c" ==? 110) ("ok" ::= 1) ("ok" ::= 0))))) ;;
  WHEN (V "ok" ==? 1) (
    ("t" ::= V "cur" + 3 ;;
     "t$b" ::= V "cur$b" ;;
     "t$e" ::= V "cur$e") ;;
    ("$v" ::= V "t" ;;
     "$a" ::= V "endp" + 0 ;;
     ASSERT (V "endp$b" <=? V "endp" + 0 &&? V "endp" + 0 + 8 <=? V "endp$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
     "mend"⟦V "$a"⟧ ::= V "t$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= 20 ;;
     "$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= BV.bor 64 9221120237041090560 (BV.shl 64 (V "sign") 63) ;;
     "$a" ::= V "val" + 8 ;;
     ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    G "ret_word_nan" ::= 1 ;;
    RET) ;;
  G "ret_word_nan" ::= 0 ;;
  RET

def word_specialBody : Cmd :=
  CALL "word_inf" [V "sign", V "cur" + 0, V "cur$b", V "cur$e", V "endp" + 0, V "endp$b", V "endp$e", V "val" + 0, V "val$b", V "val$e"] ;;
  WHEN (G "ret_word_inf" !=? 0) (
    G "ret_word_special" ::= 1 ;;
    RET) ;;
  CALL "word_nan" [V "sign", V "cur" + 0, V "cur$b", V "cur$e", V "endp" + 0, V "endp$b", V "endp$e", V "val" + 0, V "val$b", V "val$e"] ;;
  WHEN (G "ret_word_nan" !=? 0) (
    G "ret_word_special" ::= 1 ;;
    RET) ;;
  G "ret_word_special" ::= 0 ;;
  RET

def pad_copyBody : Cmd :=
  CALL "malloc" [BV.add 64 (V "n") 4] ;;
  ("h" ::= G "ret_malloc" + 0 ;;
   "h$b" ::= G "ret_malloc$b" ;;
   "h$e" ::= G "ret_malloc$e") ;;
  CALL "memcpy" [V "h" + 0, V "h$b", V "h$e", V "s" + 0, V "s$b", V "s$e", V "n"] ;;
  CALL "memset" [V "h" + V "n", V "h$b", V "h$e", 0, 4] ;;
  (G "ret_pad_copy" ::= V "h" + 0 ;;
   G "ret_pad_copy$b" ::= V "h$b" ;;
   G "ret_pad_copy$e" ::= V "h$e") ;;
  RET

/-- The keyword scanners of the library code on the padded copy of the input,
tried as the one-value parser tries them: `t`, `f`, `n` (then `nan`), else
`inf`/`infinity`/`nan`. The cursor is a stack object whose address the
scanners get. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_cls_has" : GVar), ("ret_dcls_has" : GVar), ("ret_hex4" : GVar), ("ret_scan_quoted" : GVar), ("ret_lit_true" : GVar), ("ret_lit_false" : GVar), ("ret_lit_null" : GVar), ("ret_word_inf" : GVar), ("ret_word_nan" : GVar), ("ret_word_special" : GVar), ("ret_skip_notes" : GVar), ("ret_scan_num" : GVar), ("ret_parse_scalar" : GVar), ("ret_parse_scalar$b" : GVar), ("ret_parse_scalar$e" : GVar), ("ret_pad_copy" : GVar), ("ret_pad_copy$b" : GVar), ("ret_pad_copy$e" : GVar), ("h_x" : GVar), ("h_ok" : GVar), ("h_tag" : GVar), ("h_u" : GVar), ("h_hdr" : GVar), ("h_hdr$b" : GVar), ("h_hdr$e" : GVar), ("h_curp" : GVar), ("h_curp$b" : GVar), ("h_curp$e" : GVar), ("h_cur" : GVar), ("h_cur$b" : GVar), ("h_cur$e" : GVar), ("h_val" : GVar), ("h_val$b" : GVar), ("h_val$e" : GVar)]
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
    (("main", proc [] ["$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("lit_true", proc ["cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "val", "val$b", "val$e"] ["t", "t$b", "t$e", "x", "$a", "$v"] lit_trueBody) : PName × Proc),
    (("lit_false", proc ["cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "val", "val$b", "val$e"] ["t", "t$b", "t$e", "x", "$a", "$v"] lit_falseBody) : PName × Proc),
    (("lit_null", proc ["cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "val", "val$b", "val$e"] ["t", "t$b", "t$e", "x", "$a", "$v"] lit_nullBody) : PName × Proc),
    (("word_inf", proc ["sign", "cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "val", "val$b", "val$e"] ["t", "t$b", "t$e", "c", "ok", "$a", "$v"] word_infBody) : PName × Proc),
    (("word_nan", proc ["sign", "cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "val", "val$b", "val$e"] ["t", "t$b", "t$e", "c", "ok", "$a", "$v"] word_nanBody) : PName × Proc),
    (("word_special", proc ["sign", "cur", "cur$b", "cur$e", "endp", "endp$b", "endp$e", "val", "val$b", "val$e"] ["$a", "$v"] word_specialBody) : PName × Proc),
    (("pad_copy", proc ["s", "s$b", "s$e", "n"] ["h", "h$b", "h$e", "$a", "$v"] pad_copyBody) : PName × Proc)]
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

/-- The harness's further assumption on the entry state (the API's
documented precondition, or room for what the harness allocates). -/
def contract : Assn := fun σ =>
  1 + 2 * σ.gv "$n" + 4096 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T278
