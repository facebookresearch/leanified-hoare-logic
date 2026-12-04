/-
  memsafe benchmark `memsafe_467`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T467Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T467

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
  "short" ::= 0 ;;
  IF (G "$n" <? 1) (
    "short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (G "$n" - 1 <? V "t") ("short" ::= 1)) ;;
  IF (V "short" ==? 1) (
    G "h_stage" ::= 0) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_k" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "malloc" [G "h_k" + 1] ;;
    (G "h_key" ::= G "ret_malloc" + 0 ;;
     G "h_key$b" ::= G "ret_malloc$b" ;;
     G "h_key$e" ::= G "ret_malloc$e") ;;
    CALL "memcpy" [G "h_key" + 0, G "h_key$b", G "h_key$e", G "$in" + 1, G "$in$b", G "$in$e", G "h_k"] ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "h_key" + G "h_k" ;;
     ASSERT (G "h_key$b" <=? G "h_key" + G "h_k" &&? G "h_key" + G "h_k" + 1 <=? G "h_key$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    CALL "malloc" [24] ;;
    (G "h_el" ::= G "ret_malloc" + 0 ;;
     G "h_el$b" ::= G "ret_malloc$b" ;;
     G "h_el$e" ::= G "ret_malloc$e") ;;
    (CALL "malloc" [16] ;;
     (G "h_cx" ::= G "ret_malloc" + 0 ;;
      G "h_cx$b" ::= G "ret_malloc$b" ;;
      G "h_cx$e" ::= G "ret_malloc$e") ;;
     CALL "malloc" [24] ;;
     (G "h_c" ::= G "ret_malloc" + 0 ;;
      G "h_c$b" ::= G "ret_malloc$b" ;;
      G "h_c$e" ::= G "ret_malloc$e") ;;
     CALL "open_reader" [G "$in" + (1 + G "h_k"), G "$in$b", G "$in$e", G "$n" - 1 - G "h_k", 0, G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_c" + 0, G "h_c$b", G "h_c$e"] ;;
     G "h_err" ::= G "ret_open_reader") ;;
    IF (G "h_err" !=? 0) (
      G "h_stage" ::= 1) (
      ("$a" ::= G "h_c" + 22 ;;
       ASSERT (G "h_c$b" <=? G "h_c" + 22 &&? G "h_c" + 22 + 1 <=? G "h_c$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "t" !=? 160) (
        G "h_stage" ::= 2 ;;
        "$a" ::= G "h_c" + 22 ;;
        ASSERT (G "h_c$b" <=? G "h_c" + 22 &&? G "h_c" + 22 + 1 <=? G "h_c$e") ;;
        G "h_t" ::= A "mem" (V "$a") + 256 * 0) (
        G "h_stage" ::= 3 ;;
        CALL "find_key" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_key" + 0, G "h_key$b", G "h_key$e", G "h_el" + 0, G "h_el$b", G "h_el$e"] ;;
        G "h_e" ::= G "ret_find_key")))

def find_keyBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "strlen" [V "key" + 0, V "key$b", V "key$e"] ;;
   "kl" ::= G "ret_strlen" ;;
   ("$a" ::= V "m" + 22 ;;
    ASSERT (V "m$b" <=? V "m" + 22 &&? V "m" + 22 + 1 <=? V "m$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * 0) ;;
   ASSERT (V "t" ==? 160) ;;
   CALL "descend" [V "m" + 0, V "m$b", V "m$e", V "el" + 0, V "el$b", V "el$e"] ;;
   "e" ::= G "ret_descend" ;;
   CALL "alloca" [1] ;;
   ("eqp" ::= G "ret_alloca" + 0 ;;
    "eqp$b" ::= G "ret_alloca$b" ;;
    "eqp$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [8] ;;
   ("dl" ::= G "ret_alloca" + 0 ;;
    "dl$b" ::= G "ret_alloca$b" ;;
    "dl$e" ::= G "ret_alloca$e") ;;
   IF (V "e" !=? 0) ("go" ::= 0) ("go" ::= 1) ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "el" + 16 ;;
      ASSERT (V "el$b" <=? V "el" + 16 &&? V "el" + 16 + 4 <=? V "el$e") ;;
      "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     IF (V "r" ==? 0) (
       "go" ::= 0) (
       CALL "skip_tags" [V "el" + 0, V "el$b", V "el$e"] ;;
       "e" ::= G "ret_skip_tags" ;;
       IF (V "e" !=? 0) (
         "go" ::= 0) (
         ("$a" ::= V "el" + 22 ;;
          ASSERT (V "el$b" <=? V "el" + 22 &&? V "el" + 22 + 1 <=? V "el$e") ;;
          "t" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "t" ==? 96) (
           ("$v" ::= V "kl" ;;
            "$a" ::= V "dl" + 0 ;;
            ASSERT (V "dl$b" <=? V "dl" + 0 &&? V "dl" + 0 + 8 <=? V "dl$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
            "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
            "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
            "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
            SKIP) ;;
           CALL "walk_pieces" [V "el" + 0, V "el$b", V "el$e", V "key" + 0, V "key$b", V "key$e", V "dl" + 0, V "dl$b", V "dl$e", V "eqp" + 0, V "eqp$b", V "eqp$e", V "el" + 0, V "el$b", V "el$e", 2] ;;
           "e" ::= G "ret_walk_pieces" ;;
           WHEN (V "e" ==? 0) (
             ("$a" ::= V "eqp" + 0 ;;
              ASSERT (V "eqp$b" <=? V "eqp" + 0 &&? V "eqp" + 0 + 1 <=? V "eqp$e") ;;
              "x" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "x" !=? 0) (
               CALL "load_head" [V "el" + 0, V "el$b", V "el$e"] ;;
               G "ret_find_key" ::= G "ret_load_head" ;;
               G "stk_top" ::= V "$sp" ;;
               RET))) (
           CALL "step_item" [V "el" + 0, V "el$b", V "el$e"] ;;
           "e" ::= G "ret_step_item") ;;
         WHEN (V "e" ==? 0) (
           CALL "skip_tags" [V "el" + 0, V "el$b", V "el$e"] ;;
           "e" ::= G "ret_skip_tags" ;;
           WHEN (V "e" ==? 0) (
             CALL "step_item" [V "el" + 0, V "el$b", V "el$e"] ;;
             "e" ::= G "ret_step_item")) ;;
         WHEN (V "e" !=? 0) ("go" ::= 0)))) ;;
   ("$v" ::= 255 ;;
    "$a" ::= V "el" + 22 ;;
    ASSERT (V "el$b" <=? V "el" + 22 &&? V "el" + 22 + 1 <=? V "el$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "ret_find_key" ::= V "e" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def descendBody : Cmd :=
  (("$a" ::= V "c" + 22 ;;
    ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "t" ==? 128) (
     "ok" ::= 1) (
     ("$a" ::= V "c" + 22 ;;
      ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "t" ==? 160) ("ok" ::= 1) ("ok" ::= 0))) ;;
  ASSERT (V "ok" ==? 1) ;;
  CALL "memcpy" [V "rc" + 0, V "rc$b", V "rc$e", V "c" + 0, V "c$b", V "c$e", 24] ;;
  ("$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (BV.band 8 (V "f") 16 !=? 0) (
    ("$v" ::= 4294967295 ;;
     "$a" ::= V "rc" + 16 ;;
     ASSERT (V "rc$b" <=? V "rc" + 16 &&? V "rc" + 16 + 4 <=? V "rc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    CALL "move_by" [V "rc" + 0, V "rc$b", V "rc$e", 1]) (
    CALL "take_arg" [V "rc" + 0, V "rc$b", V "rc$e"] ;;
    "len" ::= G "ret_take_arg" ;;
    ("$v" ::= BV.cast 32 (V "len") ;;
     "$a" ::= V "rc" + 16 ;;
     ASSERT (V "rc$b" <=? V "rc" + 16 &&? V "rc" + 16 + 4 <=? V "rc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$a" ::= V "rc" + 16 ;;
     ASSERT (V "rc$b" <=? V "rc" + 16 &&? V "rc" + 16 + 4 <=? V "rc$e") ;;
     "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    IF (V "r" !=? V "len") (
      "bad" ::= 1) (
      IF (V "len" ==? 4294967295) ("bad" ::= 1) ("bad" ::= 0)) ;;
    WHEN (V "bad" ==? 1) (
      CALL "copy_pos" [V "rc" + 0, V "rc$b", V "rc$e", V "c" + 0, V "c$b", V "c$e"] ;;
      G "ret_descend" ::= 1024 ;;
      RET) ;;
    ("$a" ::= V "rc" + 22 ;;
     ASSERT (V "rc$b" <=? V "rc" + 22 &&? V "rc" + 22 + 1 <=? V "rc$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "t" ==? 160) (
      ("$a" ::= V "rc" + 16 ;;
       ASSERT (V "rc$b" <=? V "rc" + 16 &&? V "rc" + 16 + 4 <=? V "rc$e") ;;
       "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "r" >? 2147483647) (
        CALL "copy_pos" [V "rc" + 0, V "rc$b", V "rc$e", V "c" + 0, V "c$b", V "c$e"] ;;
        G "ret_descend" ::= 1024 ;;
        RET) ;;
      ("$a" ::= V "rc" + 16 ;;
       ASSERT (V "rc$b" <=? V "rc" + 16 &&? V "rc" + 16 + 4 <=? V "rc$e") ;;
       "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "$v" ::= BV.mul 32 (V "r") 2 ;;
      "$a" ::= V "rc" + 16 ;;
      ASSERT (V "rc$b" <=? V "rc" + 16 &&? V "rc" + 16 + 4 <=? V "rc$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
    WHEN (V "len" ==? 0) (
      ("$v" ::= 255 ;;
       "$a" ::= V "rc" + 22 ;;
       ASSERT (V "rc$b" <=? V "rc" + 22 &&? V "rc" + 22 + 1 <=? V "rc$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_descend" ::= 0 ;;
      RET)) ;;
  ("$a" ::= V "rc" + 22 ;;
   ASSERT (V "rc$b" <=? V "rc" + 22 &&? V "rc" + 22 + 1 <=? V "rc$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.band 8 (V "t") 32 ;;
   "$a" ::= V "rc" + 23 ;;
   ASSERT (V "rc$b" <=? V "rc" + 23 &&? V "rc" + 23 + 1 <=? V "rc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  CALL "load_next_nocount" [V "rc" + 0, V "rc$b", V "rc$e"] ;;
  G "ret_descend" ::= G "ret_load_next_nocount" ;;
  RET

def ascendBody : Cmd :=
  (("$a" ::= V "c" + 22 ;;
    ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "t" ==? 128) (
     "ok" ::= 1) (
     ("$a" ::= V "c" + 22 ;;
      ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "t" ==? 160) ("ok" ::= 1) ("ok" ::= 0))) ;;
  ASSERT (V "ok" ==? 1) ;;
  ("$a" ::= V "rc" + 22 ;;
   ASSERT (V "rc$b" <=? V "rc" + 22 &&? V "rc" + 22 + 1 <=? V "rc$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * 0) ;;
  ASSERT (V "t" ==? 255) ;;
  CALL "copy_pos" [V "c" + 0, V "c$b", V "c$e", V "rc" + 0, V "rc$b", V "rc$e"] ;;
  ("$a" ::= V "rc" + 23 ;;
   ASSERT (V "rc$b" <=? V "rc" + 23 &&? V "rc" + 23 + 1 <=? V "rc$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "f") 16 !=? 0) (CALL "move_by" [V "c" + 0, V "c$b", V "c$e", 1]) ;;
  CALL "load_next" [V "c" + 0, V "c$b", V "c$e"] ;;
  G "ret_ascend" ::= G "ret_load_next" ;;
  RET

def step_recBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("$a" ::= V "c" + 22 ;;
    ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * 0) ;;
   CALL "is_scalar_kind" [V "t"] ;;
   WHEN (G "ret_is_scalar_kind" !=? 0) (
     CALL "step_scalar" [V "c" + 0, V "c$b", V "c$e"] ;;
     G "ret_step_rec" ::= G "ret_step_scalar" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("$a" ::= V "c" + 22 ;;
     ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "t" ==? 128) (
      "ok" ::= 1) (
      ("$a" ::= V "c" + 22 ;;
       ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "t" ==? 160) ("ok" ::= 1) ("ok" ::= 0))) ;;
   WHEN (V "ok" ==? 0) (
     CALL "alloca" [8] ;;
     ("lp" ::= G "ret_alloca" + 0 ;;
      "lp$b" ::= G "ret_alloca$b" ;;
      "lp$e" ::= G "ret_alloca$e") ;;
     ("$v" ::= 18446744073709551615 ;;
      "$a" ::= V "lp" + 0 ;;
      ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     CALL "copy_span" [V "c" + 0, V "c$b", V "c$e", 0, 0, 0, V "lp" + 0, V "lp$b", V "lp$e", V "c" + 0, V "c$b", V "c$e"] ;;
     G "ret_step_rec" ::= G "ret_copy_span" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "lvl" ==? 0) (
     G "ret_step_rec" ::= 1025 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "alloca" [24] ;;
   ("rc" ::= G "ret_alloca" + 0 ;;
    "rc$b" ::= G "ret_alloca$b" ;;
    "rc$e" ::= G "ret_alloca$e") ;;
   CALL "descend" [V "c" + 0, V "c$b", V "c$e", V "rc" + 0, V "rc$b", V "rc$e"] ;;
   "e" ::= G "ret_descend" ;;
   WHEN (V "e" !=? 0) (
     G "ret_step_rec" ::= V "e" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "rc" + 16 ;;
      ASSERT (V "rc$b" <=? V "rc" + 16 &&? V "rc" + 16 + 4 <=? V "rc$e") ;;
      "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     IF (V "r" ==? 0) (
       "go" ::= 0) (
       CALL "step_rec" [V "rc" + 0, V "rc$b", V "rc$e", V "lvl" - 1] ;;
       "e" ::= G "ret_step_rec" ;;
       WHEN (V "e" !=? 0) (
         G "ret_step_rec" ::= V "e" ;;
         G "stk_top" ::= V "$sp" ;;
         RET))) ;;
   CALL "ascend" [V "c" + 0, V "c$b", V "c$e", V "rc" + 0, V "rc$b", V "rc$e"] ;;
   G "ret_step_rec" ::= G "ret_ascend" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def step_itemBody : Cmd :=
  ("$a" ::= V "c" + 22 ;;
   ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * 0) ;;
  ASSERT (V "t" !=? 255) ;;
  ("$a" ::= V "c" + 16 ;;
   ASSERT (V "c$b" <=? V "c" + 16 &&? V "c" + 16 + 4 <=? V "c$e") ;;
   "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "r" ==? 0) (
    G "ret_step_item" ::= 3 ;;
    RET) ;;
  CALL "step_rec" [V "c" + 0, V "c$b", V "c$e", 1024] ;;
  G "ret_step_item" ::= G "ret_step_rec" ;;
  RET

def pieces_beginBody : Cmd :=
  (("$a" ::= V "c" + 23 ;;
    ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
    "f" ::= A "mem" (V "$a") + 256 * 0) ;;
   "$v" ::= BV.bor 8 (V "f") (BV.bor 8 8 4) ;;
   "$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "f") 16 !=? 0) (CALL "move_by" [V "c" + 0, V "c$b", V "c$e", 1]) ;;
  G "ret_pieces_begin" ::= 0 ;;
  RET

def pieces_endBody : Cmd :=
  ("$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "f") 16 !=? 0) (CALL "move_by" [V "c" + 0, V "c$b", V "c$e", 1]) ;;
  CALL "load_next" [V "c" + 0, V "c$b", V "c$e"] ;;
  G "ret_pieces_end" ::= G "ret_load_next" ;;
  RET

def piece_sizeBody : Cmd :=
  "need" ::= 1 ;;
  ("$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "f") 16 ==? 0) (
    ("$a" ::= V "c" + 23 ;;
     ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 8 (V "f") 4 ==? 0) (
      G "ret_piece_size" ::= 263 ;;
      RET)) ;;
  CALL "room_for" [V "c" + 0, V "c$b", V "c$e", 1] ;;
  WHEN (G "ret_room_for" ==? 0) (
    G "ret_piece_size" ::= 257 ;;
    RET) ;;
  (("$a" ::= V "c" + 8 ;;
    ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
    "sp" ::= A "mem" (V "$a") ;;
    "sp$b" ::= A "mbase" (V "$a") ;;
    "sp$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "sp" + 0 ;;
    ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
    "d" ::= A "mem" (V "$a") + 256 * 0) ;;
   SKIP) ;;
  WHEN (V "d" ==? 255) (
    G "ret_piece_size" ::= 263 ;;
    RET) ;;
  ("$a" ::= V "c" + 22 ;;
   ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "d") 224 !=? V "t") (
    G "ret_piece_size" ::= 260 ;;
    RET) ;;
  "d" ::= BV.band 8 (V "d") 31 ;;
  IF (V "d" <? 24) (
    "$v" ::= V "d" ;;
    "$a" ::= V "lenp" + 0 ;;
    ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) (
    IF (V "d" >? 27) (
      G "ret_piece_size" ::= 261 ;;
      RET) (
      "need" ::= BV.shl 32 1 (V "d" - 24) ;;
      CALL "room_for" [V "c" + 0, V "c$b", V "c$e", BV.add 64 1 (V "need")] ;;
      WHEN (G "ret_room_for" ==? 0) (
        G "ret_piece_size" ::= 257 ;;
        RET) ;;
      IF (V "d" <=? 25) (
        IF (V "d" ==? 25) (
          ("$a" ::= V "c" + 8 ;;
           ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
           "sp" ::= A "mem" (V "$a") ;;
           "sp$b" ::= A "mbase" (V "$a") ;;
           "sp$e" ::= A "mend" (V "$a")) ;;
          ("$a" ::= V "sp" + 1 ;;
           ASSERT (V "sp$b" <=? V "sp" + 1 &&? V "sp" + 1 + 2 <=? V "sp$e") ;;
           "val" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          "val" ::= BV.bor 16 (BV.bor 16 0 (BV.shl 16 (BV.band 16 (BV.lshr 16 (V "val") 0) 255) 8)) (BV.shl 16 (BV.band 16 (BV.lshr 16 (V "val") 8) 255) 0)) (
          ("$a" ::= V "c" + 8 ;;
           ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
           "sp" ::= A "mem" (V "$a") ;;
           "sp$b" ::= A "mbase" (V "$a") ;;
           "sp$e" ::= A "mend" (V "$a")) ;;
          ("$a" ::= V "sp" + 1 ;;
           ASSERT (V "sp$b" <=? V "sp" + 1 &&? V "sp" + 1 + 1 <=? V "sp$e") ;;
           "val" ::= A "mem" (V "$a") + 256 * 0) ;;
          SKIP)) (
        IF (V "d" ==? 26) (
          ("$a" ::= V "c" + 8 ;;
           ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
           "sp" ::= A "mem" (V "$a") ;;
           "sp$b" ::= A "mbase" (V "$a") ;;
           "sp$e" ::= A "mend" (V "$a")) ;;
          ("$a" ::= V "sp" + 1 ;;
           ASSERT (V "sp$b" <=? V "sp" + 1 &&? V "sp" + 1 + 4 <=? V "sp$e") ;;
           "val" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          "val" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 0 (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "val") 0) 255) 24)) (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "val") 8) 255) 16)) (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "val") 16) 255) 8)) (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "val") 24) 255) 0)) (
          ("$a" ::= V "c" + 8 ;;
           ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
           "sp" ::= A "mem" (V "$a") ;;
           "sp$b" ::= A "mbase" (V "$a") ;;
           "sp$e" ::= A "mend" (V "$a")) ;;
          ("$a" ::= V "sp" + 1 ;;
           ASSERT (V "sp$b" <=? V "sp" + 1 &&? V "sp" + 1 + 8 <=? V "sp$e") ;;
           "val" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          "val" ::= BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 0 (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "val") 0) 255) 56)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "val") 8) 255) 48)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "val") 16) 255) 40)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "val") 24) 255) 32)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "val") 32) 255) 24)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "val") 40) 255) 16)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "val") 48) 255) 8)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "val") 56) 255) 0))) ;;
      ("$v" ::= V "val" ;;
       "$a" ::= V "lenp" + 0 ;;
       ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$a" ::= V "lenp" + 0 ;;
       ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      WHEN (V "x" !=? V "val") (
        G "ret_piece_size" ::= 1024 ;;
        RET) ;;
      "need" ::= BV.add 64 (V "need") 1)) ;;
  ("$v" ::= V "need" ;;
   "$a" ::= V "offp" + 0 ;;
   ASSERT (V "offp$b" <=? V "offp" + 0 &&? V "offp" + 0 + 8 <=? V "offp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_piece_size" ::= 0 ;;
  RET

def take_spanBody : Cmd :=
  ("$a" ::= V "c" + 8 ;;
   ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  ("p" ::= V "p" + V "off" ;;
   "p$b" ::= V "p$b" ;;
   "p$e" ::= V "p$e") ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "c" + 8 ;;
   ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "p$b" ;;
   "mend"⟦V "$a"⟧ ::= V "p$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  CALL "room_for" [V "c" + 0, V "c$b", V "c$e", V "k"] ;;
  WHEN (G "ret_room_for" !=? 0) (
    ("$a" ::= V "c" + 8 ;;
     ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    ("$v" ::= V "p" ;;
     "$a" ::= V "pp" + 0 ;;
     ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "p$b" ;;
     "mend"⟦V "$a"⟧ ::= V "p$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$a" ::= V "c" + 8 ;;
     ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    ("p" ::= V "p" + V "k" ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    ("$v" ::= V "p" ;;
     "$a" ::= V "c" + 8 ;;
     ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "p$b" ;;
     "mend"⟦V "$a"⟧ ::= V "p$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_take_span" ::= 0 ;;
    RET) ;;
  G "ret_take_span" ::= 257 ;;
  RET

def piece_getBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("offp" ::= G "ret_alloca" + 0 ;;
    "offp$b" ::= G "ret_alloca$b" ;;
    "offp$e" ::= G "ret_alloca$e") ;;
   CALL "piece_size" [V "c" + 0, V "c$b", V "c$e", V "offp" + 0, V "offp$b", V "offp$e", V "lenp" + 0, V "lenp$b", V "lenp$e"] ;;
   "e" ::= G "ret_piece_size" ;;
   WHEN (V "e" !=? 0) (
     G "ret_piece_get" ::= V "e" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "offp" + 0 ;;
    ASSERT (V "offp$b" <=? V "offp" + 0 &&? V "offp" + 0 + 8 <=? V "offp$e") ;;
    "off" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "lenp" + 0 ;;
    ASSERT (V "lenp$b" <=? V "lenp" + 0 &&? V "lenp" + 0 + 8 <=? V "lenp$e") ;;
    "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   CALL "take_span" [V "c" + 0, V "c$b", V "c$e", V "pp" + 0, V "pp$b", V "pp$e", V "off", V "k"] ;;
   "e" ::= G "ret_take_span" ;;
   WHEN (V "e" !=? 0) (
     G "ret_piece_get" ::= V "e" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("$a" ::= V "c" + 23 ;;
     ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * 0) ;;
    "$v" ::= BV.band 8 (V "f") (BV.compl 8 4) ;;
    "$a" ::= V "c" + 23 ;;
    ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "ret_piece_get" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def visit_noneBody : Cmd :=
  G "ret_visit_none" ::= 1 ;;
  RET

def visit_copyBody : Cmd :=
  CALL "memcpy" [V "d" + 0, V "d$b", V "d$e", V "s" + 0, V "s$b", V "s$e", V "k"] ;;
  G "ret_visit_copy" ::= G "ret_memcpy" ;;
  RET

def visit_cmpBody : Cmd :=
  CALL "memcmp" [V "d" + 0, V "d$b", V "d$e", V "s" + 0, V "s$b", V "s$e", V "k"] ;;
  IF (G "ret_memcmp" ==? 0) (
    G "ret_visit_cmp" ::= 1 ;;
    RET) (
    G "ret_visit_cmp" ::= 0 ;;
    RET)

def walk_piecesBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("total" ::= 0 ;;
   CALL "alloca" [8] ;;
   ("pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   (("$a" ::= V "v" + 22 ;;
     ASSERT (V "v$b" <=? V "v" + 22 &&? V "v" + 22 + 1 <=? V "v$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "t" ==? 64) (
      "ok" ::= 1) (
      ("$a" ::= V "v" + 22 ;;
       ASSERT (V "v$b" <=? V "v" + 22 &&? V "v" + 22 + 1 <=? V "v$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "t" ==? 96) ("ok" ::= 1) ("ok" ::= 0))) ;;
   ASSERT (V "ok" ==? 1) ;;
   WHEN (V "nx" ==? 0) (
     CALL "alloca" [24] ;;
     "nx" ::= G "ret_alloca" + 0 ;;
     "nx$b" ::= G "ret_alloca$b" ;;
     "nx$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "nx" + 0, V "nx$b", V "nx$e", V "v" + 0, V "v$b", V "v$e", 24] ;;
   ("$v" ::= 1 ;;
    "$a" ::= V "resp" + 0 ;;
    ASSERT (V "resp$b" <=? V "resp" + 0 &&? V "resp" + 0 + 1 <=? V "resp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "pieces_begin" [V "nx" + 0, V "nx$b", V "nx$e"] ;;
   WHEN (G "ret_pieces_begin" !=? 0) (
     G "ret_walk_pieces" ::= G "ret_pieces_begin" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "alloca" [8] ;;
   ("clp" ::= G "ret_alloca" + 0 ;;
    "clp$b" ::= G "ret_alloca$b" ;;
    "clp$e" ::= G "ret_alloca$e") ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     CALL "piece_get" [V "nx" + 0, V "nx$b", V "nx$e", V "pp" + 0, V "pp$b", V "pp$e", V "clp" + 0, V "clp$b", V "clp$e"] ;;
     "e" ::= G "ret_piece_get" ;;
     IF (V "e" ==? 263) (
       "go" ::= 0) (
       WHEN (V "e" !=? 0) (
         G "ret_walk_pieces" ::= V "e" ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "clp" + 0 ;;
        ASSERT (V "clp$b" <=? V "clp" + 0 &&? V "clp" + 0 + 8 <=? V "clp$e") ;;
        "ck" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       WHEN (V "total" + V "ck" >=? 18446744073709551616) (
         G "ret_walk_pieces" ::= 1024 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       "nt" ::= V "total" + V "ck" ;;
       "ok" ::= 0 ;;
       ("$a" ::= V "resp" + 0 ;;
        ASSERT (V "resp$b" <=? V "resp" + 0 &&? V "resp" + 0 + 1 <=? V "resp$e") ;;
        "res" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "res" !=? 0) (
         ("$a" ::= V "blp" + 0 ;;
          ASSERT (V "blp$b" <=? V "blp" + 0 &&? V "blp" + 0 + 8 <=? V "blp$e") ;;
          "bl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         WHEN (V "nt" <=? V "bl") ("ok" ::= 1)) ;;
       IF (V "ok" ==? 1) (
         IF (V "buf" ==? 0) (
           "q" ::= V "buf" + 0 ;;
           "q$b" ::= V "buf$b" ;;
           "q$e" ::= V "buf$e") (
           "q" ::= V "buf" + V "total" ;;
           "q$b" ::= V "buf$b" ;;
           "q$e" ::= V "buf$e") ;;
         ("$a" ::= V "pp" + 0 ;;
          ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
          "s" ::= A "mem" (V "$a") ;;
          "s$b" ::= A "mbase" (V "$a") ;;
          "s$e" ::= A "mend" (V "$a")) ;;
         ("$a" ::= V "clp" + 0 ;;
          ASSERT (V "clp$b" <=? V "clp" + 0 &&? V "clp" + 0 + 8 <=? V "clp$e") ;;
          "ck" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         IF (V "fn" ==? 0) (
           CALL "visit_none" [V "q" + 0, V "q$b", V "q$e", V "s" + 0, V "s$b", V "s$e", V "ck"] ;;
           "r" ::= G "ret_visit_none") (
           IF (V "fn" ==? 1) (
             CALL "visit_copy" [V "q" + 0, V "q$b", V "q$e", V "s" + 0, V "s$b", V "s$e", V "ck"] ;;
             "r" ::= G "ret_visit_copy") (
             CALL "visit_cmp" [V "q" + 0, V "q$b", V "q$e", V "s" + 0, V "s$b", V "s$e", V "ck"] ;;
             "r" ::= G "ret_visit_cmp")) ;;
         IF (V "r" !=? 0) (
           "$v" ::= 1 ;;
           "$a" ::= V "resp" + 0 ;;
           ASSERT (V "resp$b" <=? V "resp" + 0 &&? V "resp" + 0 + 1 <=? V "resp$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) (
           "$v" ::= 0 ;;
           "$a" ::= V "resp" + 0 ;;
           ASSERT (V "resp$b" <=? V "resp" + 0 &&? V "resp" + 0 + 1 <=? V "resp$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP)) (
         "$v" ::= 0 ;;
         "$a" ::= V "resp" + 0 ;;
         ASSERT (V "resp$b" <=? V "resp" + 0 &&? V "resp" + 0 + 1 <=? V "resp$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       "total" ::= V "nt")) ;;
   "ok" ::= 0 ;;
   ("$a" ::= V "resp" + 0 ;;
    ASSERT (V "resp$b" <=? V "resp" + 0 &&? V "resp" + 0 + 1 <=? V "resp$e") ;;
    "res" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "res" !=? 0) (
     ("$a" ::= V "blp" + 0 ;;
      ASSERT (V "blp$b" <=? V "blp" + 0 &&? V "blp" + 0 + 8 <=? V "blp$e") ;;
      "bl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "total" <? V "bl") ("ok" ::= 1)) ;;
   WHEN (V "ok" ==? 1) (
     CALL "alloca" [1] ;;
     ("zb" ::= G "ret_alloca" + 0 ;;
      "zb$b" ::= G "ret_alloca$b" ;;
      "zb$e" ::= G "ret_alloca$e") ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "zb" + 0 ;;
      ASSERT (V "zb$b" <=? V "zb" + 0 &&? V "zb" + 0 + 1 <=? V "zb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     IF (V "buf" ==? 0) (
       "q" ::= V "buf" + 0 ;;
       "q$b" ::= V "buf$b" ;;
       "q$e" ::= V "buf$e") (
       "q" ::= V "buf" + V "total" ;;
       "q$b" ::= V "buf$b" ;;
       "q$e" ::= V "buf$e") ;;
     IF (V "fn" ==? 0) (
       CALL "visit_none" [V "q" + 0, V "q$b", V "q$e", V "zb" + 0, V "zb$b", V "zb$e", 1] ;;
       "r" ::= G "ret_visit_none") (
       IF (V "fn" ==? 1) (
         CALL "visit_copy" [V "q" + 0, V "q$b", V "q$e", V "zb" + 0, V "zb$b", V "zb$e", 1] ;;
         "r" ::= G "ret_visit_copy") (
         CALL "visit_cmp" [V "q" + 0, V "q$b", V "q$e", V "zb" + 0, V "zb$b", V "zb$e", 1] ;;
         "r" ::= G "ret_visit_cmp")) ;;
     IF (V "r" !=? 0) (
       "$v" ::= 1 ;;
       "$a" ::= V "resp" + 0 ;;
       ASSERT (V "resp$b" <=? V "resp" + 0 &&? V "resp" + 0 + 1 <=? V "resp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) (
       "$v" ::= 0 ;;
       "$a" ::= V "resp" + 0 ;;
       ASSERT (V "resp$b" <=? V "resp" + 0 &&? V "resp" + 0 + 1 <=? V "resp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP)) ;;
   ("$v" ::= V "total" ;;
    "$a" ::= V "blp" + 0 ;;
    ASSERT (V "blp$b" <=? V "blp" + 0 &&? V "blp" + 0 + 8 <=? V "blp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "pieces_end" [V "nx" + 0, V "nx$b", V "nx$e"] ;;
   G "ret_walk_pieces" ::= G "ret_pieces_end" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def copy_spanBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("allp" ::= G "ret_alloca" + 0 ;;
    "allp$b" ::= G "ret_alloca$b" ;;
    "allp$e" ::= G "ret_alloca$e") ;;
   IF (V "buf" !=? 0) ("fn" ::= 1) ("fn" ::= 0) ;;
   CALL "walk_pieces" [V "v" + 0, V "v$b", V "v$e", V "buf" + 0, V "buf$b", V "buf$e", V "blp" + 0, V "blp$b", V "blp$e", V "allp" + 0, V "allp$b", V "allp$e", V "nx" + 0, V "nx$b", V "nx$e", V "fn"] ;;
   "e" ::= G "ret_walk_pieces" ;;
   WHEN (V "e" !=? 0) (
     G "ret_copy_span" ::= V "e" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "allp" + 0 ;;
    ASSERT (V "allp$b" <=? V "allp" + 0 &&? V "allp" + 0 + 1 <=? V "allp$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "x" !=? 0) (
     G "ret_copy_span" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     G "ret_copy_span" ::= (Expr.lit (-2147483648)) ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
  G "stk_top" ::= V "$sp"

def room_forBody : Cmd :=
  ("$a" ::= V "c" + 0 ;;
   ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 8 <=? V "c$e") ;;
   "cx" ::= A "mem" (V "$a") ;;
   "cx$b" ::= A "mbase" (V "$a") ;;
   "cx$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "cx" + 0 ;;
   ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
   "e" ::= A "mem" (V "$a") ;;
   "e$b" ::= A "mbase" (V "$a") ;;
   "e$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "c" + 8 ;;
   ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  IF (BV.ule 64 (V "k") (BV.cast 64 (V "e" - V "p"))) (
    G "ret_room_for" ::= 1 ;;
    RET) (
    G "ret_room_for" ::= 0 ;;
    RET)

def move_byBody : Cmd :=
  ("$a" ::= V "c" + 8 ;;
   ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  ("p" ::= V "p" + V "k" ;;
   "p$b" ::= V "p$b" ;;
   "p$e" ::= V "p$e") ;;
  "$v" ::= V "p" ;;
  "$a" ::= V "c" + 8 ;;
  ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "p$b" ;;
  "mend"⟦V "$a"⟧ ::= V "p$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def copy_posBody : Cmd :=
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
   "cx" ::= A "mem" (V "$a") ;;
   "cx$b" ::= A "mbase" (V "$a") ;;
   "cx$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "m") 1 !=? 0) (
    ("$a" ::= V "s" + 8 ;;
     ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
     "t" ::= A "mem" (V "$a") ;;
     "t$b" ::= A "mbase" (V "$a") ;;
     "t$e" ::= A "mend" (V "$a")) ;;
    "$v" ::= V "t" ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 8 <=? V "d$e") ;;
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
    SKIP) (
    ("$a" ::= V "s" + 8 ;;
     ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
     "t" ::= A "mem" (V "$a") ;;
     "t$b" ::= A "mbase" (V "$a") ;;
     "t$e" ::= A "mend" (V "$a")) ;;
    "$v" ::= V "t" ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 8 <=? V "d$e") ;;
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
    SKIP)

def wide_argBody : Cmd :=
  ("$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "f") 2 ==? 0) (
    ("$a" ::= V "c" + 22 ;;
     ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "t" !=? 250) (
      ("$a" ::= V "c" + 22 ;;
       ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
      ASSERT (V "t" ==? 251))) ;;
  ("$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (BV.band 8 (V "f") 1 !=? 0) (
    (("$a" ::= V "c" + 8 ;;
      ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
      "sp" ::= A "mem" (V "$a") ;;
      "sp$b" ::= A "mbase" (V "$a") ;;
      "sp$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "sp" + 1 ;;
      ASSERT (V "sp$b" <=? V "sp" + 1 &&? V "sp" + 1 + 8 <=? V "sp$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "x" ::= BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 0 (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "x") 0) 255) 56)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "x") 8) 255) 48)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "x") 16) 255) 40)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "x") 24) 255) 32)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "x") 32) 255) 24)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "x") 40) 255) 16)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "x") 48) 255) 8)) (BV.shl 64 (BV.band 64 (BV.lshr 64 (V "x") 56) 255) 0)) ;;
    G "ret_wide_arg" ::= V "x" ;;
    RET) (
    (("$a" ::= V "c" + 8 ;;
      ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
      "sp" ::= A "mem" (V "$a") ;;
      "sp$b" ::= A "mbase" (V "$a") ;;
      "sp$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "sp" + 1 ;;
      ASSERT (V "sp$b" <=? V "sp" + 1 &&? V "sp" + 1 + 4 <=? V "sp$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "x" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 0 (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "x") 0) 255) 24)) (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "x") 8) 255) 16)) (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "x") 16) 255) 8)) (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "x") 24) 255) 0)) ;;
    G "ret_wide_arg" ::= V "x" ;;
    RET)

def arg_valueBody : Cmd :=
  ("$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (BV.band 8 (V "f") 2 !=? 0) (
    CALL "wide_arg" [V "c" + 0, V "c$b", V "c$e"] ;;
    G "ret_arg_value" ::= G "ret_wide_arg" ;;
    RET) (
    ("$a" ::= V "c" + 20 ;;
     ASSERT (V "c$b" <=? V "c" + 20 &&? V "c" + 20 + 2 <=? V "c$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    G "ret_arg_value" ::= V "x" ;;
    RET)

def take_argBody : Cmd :=
  CALL "arg_value" [V "c" + 0, V "c$b", V "c$e"] ;;
  "v" ::= G "ret_arg_value" ;;
  (("$a" ::= V "c" + 8 ;;
    ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
    "sp" ::= A "mem" (V "$a") ;;
    "sp$b" ::= A "mbase" (V "$a") ;;
    "sp$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "sp" + 0 ;;
    ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
    "d" ::= A "mem" (V "$a") + 256 * 0) ;;
   SKIP) ;;
  "d" ::= BV.band 8 (V "d") 31 ;;
  IF (V "d" <? 24) ("need" ::= 0) ("need" ::= BV.shl 32 1 (V "d" - 24)) ;;
  CALL "move_by" [V "c" + 0, V "c$b", V "c$e", BV.add 64 (V "need") 1] ;;
  G "ret_take_arg" ::= V "v" ;;
  RET

def is_scalar_kindBody : Cmd :=
  IF (V "t" !=? 96 &&? V "t" !=? 64 &&? V "t" !=? 128 &&? V "t" !=? 160) (
    G "ret_is_scalar_kind" ::= 1 ;;
    RET) (
    G "ret_is_scalar_kind" ::= 0 ;;
    RET)

def load_headBody : Cmd :=
  ("$v" ::= 255 ;;
   "$a" ::= V "c" + 22 ;;
   ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (("$a" ::= V "c" + 23 ;;
    ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
    "f" ::= A "mem" (V "$a") + 256 * 0) ;;
   "$v" ::= BV.band 8 (V "f") (BV.bor 8 32 64) ;;
   "$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  CALL "room_for" [V "c" + 0, V "c$b", V "c$e", 1] ;;
  WHEN (G "ret_room_for" ==? 0) (
    G "ret_load_head" ::= 257 ;;
    RET) ;;
  (("$a" ::= V "c" + 8 ;;
    ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
    "sp" ::= A "mem" (V "$a") ;;
    "sp$b" ::= A "mbase" (V "$a") ;;
    "sp$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "sp" + 0 ;;
    ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
    "d" ::= A "mem" (V "$a") + 256 * 0) ;;
   SKIP) ;;
  "ty" ::= BV.band 8 (V "d") 224 ;;
  ("$v" ::= V "ty" ;;
   "$a" ::= V "c" + 22 ;;
   ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "d" ::= BV.band 8 (V "d") 31 ;;
  ("$v" ::= V "d" ;;
   "$a" ::= V "c" + 20 ;;
   ASSERT (V "c$b" <=? V "c" + 20 &&? V "c" + 20 + 2 <=? V "c$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  WHEN (V "d" >? 27) (
    WHEN (V "d" !=? 31) (
      IF (V "ty" ==? 224) (
        G "ret_load_head" ::= 259 ;;
        RET) (
        G "ret_load_head" ::= 261 ;;
        RET)) ;;
    CALL "is_scalar_kind" [V "ty"] ;;
    WHEN (G "ret_is_scalar_kind" ==? 0) (
      (("$a" ::= V "c" + 23 ;;
        ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
        "f" ::= A "mem" (V "$a") + 256 * 0) ;;
       "$v" ::= BV.bor 8 (V "f") 16 ;;
       "$a" ::= V "c" + 23 ;;
       ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= V "ty" ;;
       "$a" ::= V "c" + 22 ;;
       ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_load_head" ::= 0 ;;
      RET) ;;
    IF (V "ty" ==? 224) (
      G "ret_load_head" ::= 258 ;;
      RET) (
      G "ret_load_head" ::= 261 ;;
      RET)) ;;
  IF (V "d" <? 24) ("need" ::= 0) ("need" ::= BV.shl 32 1 (V "d" - 24)) ;;
  WHEN (V "need" !=? 0) (
    CALL "room_for" [V "c" + 0, V "c$b", V "c$e", BV.add 64 (V "need") 1] ;;
    WHEN (G "ret_room_for" ==? 0) (
      G "ret_load_head" ::= 257 ;;
      RET) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "c" + 20 ;;
     ASSERT (V "c$b" <=? V "c" + 20 &&? V "c" + 20 + 2 <=? V "c$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    IF (V "need" ==? 1) (
      (("$a" ::= V "c" + 8 ;;
        ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
        "sp" ::= A "mem" (V "$a") ;;
        "sp$b" ::= A "mbase" (V "$a") ;;
        "sp$e" ::= A "mend" (V "$a")) ;;
       ("$a" ::= V "sp" + 1 ;;
        ASSERT (V "sp$b" <=? V "sp" + 1 &&? V "sp" + 1 + 1 <=? V "sp$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       SKIP) ;;
      "$v" ::= V "x" ;;
      "$a" ::= V "c" + 20 ;;
      ASSERT (V "c$b" <=? V "c" + 20 &&? V "c" + 20 + 2 <=? V "c$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) (
      IF (V "need" ==? 2) (
        ("$a" ::= V "c" + 8 ;;
         ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
         "sp" ::= A "mem" (V "$a") ;;
         "sp$b" ::= A "mbase" (V "$a") ;;
         "sp$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "sp" + 1 ;;
         ASSERT (V "sp$b" <=? V "sp" + 1 &&? V "sp" + 1 + 2 <=? V "sp$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$v" ::= V "x" ;;
         "$a" ::= V "c" + 20 ;;
         ASSERT (V "c$b" <=? V "c" + 20 &&? V "c" + 20 + 2 <=? V "c$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("$a" ::= V "c" + 20 ;;
         ASSERT (V "c$b" <=? V "c" + 20 &&? V "c" + 20 + 2 <=? V "c$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        "$v" ::= BV.bor 16 (BV.bor 16 0 (BV.shl 16 (BV.band 16 (BV.lshr 16 (V "x") 0) 255) 8)) (BV.shl 16 (BV.band 16 (BV.lshr 16 (V "x") 8) 255) 0) ;;
        "$a" ::= V "c" + 20 ;;
        ASSERT (V "c$b" <=? V "c" + 20 &&? V "c" + 20 + 2 <=? V "c$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        SKIP) (
        ("$a" ::= V "c" + 23 ;;
         ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
         "f" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.bor 8 (V "f") (BV.band 8 (V "d") 3) ;;
        "$a" ::= V "c" + 23 ;;
        ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP))) ;;
  "mt" ::= BV.lshr 8 (V "ty") 5 ;;
  IF (V "mt" ==? 1) (
    (("$a" ::= V "c" + 23 ;;
      ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
      "f" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= BV.bor 8 (V "f") 4 ;;
     "$a" ::= V "c" + 23 ;;
     ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "$v" ::= 0 ;;
    "$a" ::= V "c" + 22 ;;
    ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) (
    WHEN (V "mt" ==? 7) (
      IF (V "d" ==? 20) (
        ("$v" ::= 0 ;;
         "$a" ::= V "c" + 20 ;;
         ASSERT (V "c$b" <=? V "c" + 20 &&? V "c" + 20 + 2 <=? V "c$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        "$v" ::= 245 ;;
        "$a" ::= V "c" + 22 ;;
        ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        IF (V "d" ==? 26 ||? V "d" ==? 27 ||? V "d" ==? 21 ||? V "d" ==? 22 ||? V "d" ==? 23 ||? V "d" ==? 25) (
          WHEN (V "d" ==? 26 ||? V "d" ==? 27) (
            ("$a" ::= V "c" + 23 ;;
             ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
             "f" ::= A "mem" (V "$a") + 256 * 0) ;;
            "$v" ::= BV.bor 8 (V "f") 2 ;;
            "$a" ::= V "c" + 23 ;;
            ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
          (("$a" ::= V "c" + 8 ;;
            ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
            "sp" ::= A "mem" (V "$a") ;;
            "sp$b" ::= A "mbase" (V "$a") ;;
            "sp$e" ::= A "mend" (V "$a")) ;;
           ("$a" ::= V "sp" + 0 ;;
            ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           SKIP) ;;
          "$v" ::= V "x" ;;
          "$a" ::= V "c" + 22 ;;
          ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) (
          IF (V "d" ==? 24) (
            ("$a" ::= V "c" + 20 ;;
             ASSERT (V "c$b" <=? V "c" + 20 &&? V "c" + 20 + 2 <=? V "c$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            WHEN (V "a" <? 32) (
              ("$v" ::= 255 ;;
               "$a" ::= V "c" + 22 ;;
               ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              G "ret_load_head" ::= 262 ;;
              RET)) (
            WHEN (V "d" ==? 28 ||? V "d" ==? 29 ||? V "d" ==? 30 ||? V "d" ==? 31) (
              FAIL ;;
              G "ret_load_head" ::= 258 ;;
              RET)))))) ;;
  G "ret_load_head" ::= 0 ;;
  RET

def load_next_nocountBody : Cmd :=
  ("$a" ::= V "c" + 16 ;;
   ASSERT (V "c$b" <=? V "c" + 16 &&? V "c" + 16 + 4 <=? V "c$e") ;;
   "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "brk" ::= 0 ;;
  WHEN (V "r" ==? 4294967295) (
    CALL "room_for" [V "c" + 0, V "c$b", V "c$e", 1] ;;
    WHEN (G "ret_room_for" !=? 0) (
      (("$a" ::= V "c" + 8 ;;
        ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
        "sp" ::= A "mem" (V "$a") ;;
        "sp$b" ::= A "mbase" (V "$a") ;;
        "sp$e" ::= A "mend" (V "$a")) ;;
       ("$a" ::= V "sp" + 0 ;;
        ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
        "b" ::= A "mem" (V "$a") + 256 * 0) ;;
       SKIP) ;;
      WHEN (V "b" ==? 255) ("brk" ::= 1))) ;;
  WHEN (V "brk" ==? 1) (
    "bad" ::= 0 ;;
    ("$a" ::= V "c" + 23 ;;
     ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 8 (V "f") 32 !=? 0) (
      ("$a" ::= V "c" + 23 ;;
       ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
       "f" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (BV.band 8 (V "f") 64 !=? 0) ("bad" ::= 1)) ;;
    WHEN (V "bad" ==? 0) (
      ("$a" ::= V "c" + 22 ;;
       ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "t" ==? 192) ("bad" ::= 1)) ;;
    WHEN (V "bad" ==? 1) (
      G "ret_load_next_nocount" ::= 258 ;;
      RET) ;;
    ("$v" ::= 255 ;;
     "$a" ::= V "c" + 22 ;;
     ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "c" + 16 ;;
     ASSERT (V "c$b" <=? V "c" + 16 &&? V "c" + 16 + 4 <=? V "c$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    (("$a" ::= V "c" + 23 ;;
      ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
      "f" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= BV.bor 8 (V "f") 16 ;;
     "$a" ::= V "c" + 23 ;;
     ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_load_next_nocount" ::= 0 ;;
    RET) ;;
  CALL "load_head" [V "c" + 0, V "c$b", V "c$e"] ;;
  G "ret_load_next_nocount" ::= G "ret_load_head" ;;
  RET

def load_nextBody : Cmd :=
  ("$a" ::= V "c" + 22 ;;
   ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "t" !=? 192) ("counts" ::= 1) ("counts" ::= 0) ;;
  ("$a" ::= V "c" + 16 ;;
   ASSERT (V "c$b" <=? V "c" + 16 &&? V "c" + 16 + 4 <=? V "c$e") ;;
   "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "r" !=? 4294967295 &&? V "counts" ==? 1) (
    ("$a" ::= V "c" + 16 ;;
     ASSERT (V "c$b" <=? V "c" + 16 &&? V "c" + 16 + 4 <=? V "c$e") ;;
     "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "r" ::= BV.sub 32 (V "r") 1 ;;
    ("$v" ::= V "r" ;;
     "$a" ::= V "c" + 16 ;;
     ASSERT (V "c$b" <=? V "c" + 16 &&? V "c" + 16 + 4 <=? V "c$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    WHEN (V "r" ==? 0) (
      ("$v" ::= 255 ;;
       "$a" ::= V "c" + 22 ;;
       ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      (("$a" ::= V "c" + 23 ;;
        ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
        "f" ::= A "mem" (V "$a") + 256 * 0) ;;
       "$v" ::= BV.band 8 (V "f") (BV.compl 8 16) ;;
       "$a" ::= V "c" + 23 ;;
       ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_load_next" ::= 0 ;;
      RET)) ;;
  WHEN (V "counts" ==? 1) (
    ("$a" ::= V "c" + 23 ;;
     ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * 0) ;;
    "$v" ::= BV.xor 8 (V "f") 64 ;;
    "$a" ::= V "c" + 23 ;;
    ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  CALL "load_next_nocount" [V "c" + 0, V "c$b", V "c$e"] ;;
  G "ret_load_next" ::= G "ret_load_next_nocount" ;;
  RET

def step_scalarBody : Cmd :=
  CALL "take_arg" [V "c" + 0, V "c$b", V "c$e"] ;;
  "len" ::= G "ret_take_arg" ;;
  ("$a" ::= V "c" + 22 ;;
   ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "t" ==? 64) (
    "isstr" ::= 1) (
    ("$a" ::= V "c" + 22 ;;
     ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "t" ==? 96) ("isstr" ::= 1) ("isstr" ::= 0)) ;;
  WHEN (V "isstr" ==? 1) (
    ASSERT (V "len" ==? BV.cast 64 (V "len")) ;;
    ("$a" ::= V "c" + 23 ;;
     ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * 0) ;;
    ASSERT (BV.band 8 (V "f") 16 ==? 0) ;;
    CALL "move_by" [V "c" + 0, V "c$b", V "c$e", V "len"]) ;;
  CALL "load_next" [V "c" + 0, V "c$b", V "c$e"] ;;
  G "ret_step_scalar" ::= G "ret_load_next" ;;
  RET

def open_readerBody : Cmd :=
  CALL "memset" [V "cx" + 0, V "cx$b", V "cx$e", 0, 16] ;;
  ("e" ::= V "buf" + V "size" ;;
   "e$b" ::= V "buf$b" ;;
   "e$e" ::= V "buf$e") ;;
  ("$v" ::= V "e" ;;
   "$a" ::= V "cx" + 0 ;;
   ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "e$b" ;;
   "mend"⟦V "$a"⟧ ::= V "e$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "mode" ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "cx" ;;
   "$a" ::= V "c" + 0 ;;
   ASSERT (V "c$b" <=? V "c" + 0 &&? V "c" + 0 + 8 <=? V "c$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "cx$b" ;;
   "mend"⟦V "$a"⟧ ::= V "cx$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "buf" ;;
   "$a" ::= V "c" + 8 ;;
   ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 8 <=? V "c$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "buf$b" ;;
   "mend"⟦V "$a"⟧ ::= V "buf$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "c" + 16 ;;
   ASSERT (V "c$b" <=? V "c" + 16 &&? V "c" + 16 + 4 <=? V "c$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "c" + 23 ;;
   ASSERT (V "c$b" <=? V "c" + 23 &&? V "c" + 23 + 1 <=? V "c$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  CALL "load_head" [V "c" + 0, V "c$b", V "c$e"] ;;
  G "ret_open_reader" ::= G "ret_load_head" ;;
  RET

def step_flatBody : Cmd :=
  ("$a" ::= V "c" + 22 ;;
   ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * 0) ;;
  ASSERT (V "t" !=? 255) ;;
  ("$a" ::= V "c" + 22 ;;
   ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * 0) ;;
  CALL "is_scalar_kind" [V "t"] ;;
  ASSERT (G "ret_is_scalar_kind" !=? 0) ;;
  ("$a" ::= V "c" + 16 ;;
   ASSERT (V "c$b" <=? V "c" + 16 &&? V "c" + 16 + 4 <=? V "c$e") ;;
   "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "r" ==? 0) (
    G "ret_step_flat" ::= 3 ;;
    RET) ;;
  CALL "step_scalar" [V "c" + 0, V "c$b", V "c$e"] ;;
  G "ret_step_flat" ::= G "ret_step_scalar" ;;
  RET

def skip_tagsBody : Cmd :=
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "c" + 22 ;;
     ASSERT (V "c$b" <=? V "c" + 22 &&? V "c" + 22 + 1 <=? V "c$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "t" ==? 192) (
      CALL "step_flat" [V "c" + 0, V "c$b", V "c$e"] ;;
      WHEN (G "ret_step_flat" !=? 0) (
        G "ret_skip_tags" ::= G "ret_step_flat" ;;
        RET)) (
      "go" ::= 0)) ;;
  G "ret_skip_tags" ::= 0 ;;
  RET

/-- The first input byte `k` is the length of a key, the next `k` bytes the key,
copied into a zero-terminated heap string; a reader of the library code
opens over the rest. When the item is a map, look the key up with a second heap cursor. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_room_for" : GVar), ("ret_wide_arg" : GVar), ("ret_arg_value" : GVar), ("ret_take_arg" : GVar), ("ret_is_scalar_kind" : GVar), ("ret_load_head" : GVar), ("ret_load_next_nocount" : GVar), ("ret_load_next" : GVar), ("ret_step_scalar" : GVar), ("ret_open_reader" : GVar), ("ret_step_flat" : GVar), ("ret_skip_tags" : GVar), ("ret_pieces_begin" : GVar), ("ret_pieces_end" : GVar), ("ret_piece_size" : GVar), ("ret_take_span" : GVar), ("ret_piece_get" : GVar), ("ret_visit_none" : GVar), ("ret_visit_cmp" : GVar), ("ret_walk_pieces" : GVar), ("ret_copy_span" : GVar), ("ret_visit_copy" : GVar), ("ret_descend" : GVar), ("ret_ascend" : GVar), ("ret_step_rec" : GVar), ("ret_step_item" : GVar), ("h_err" : GVar), ("h_cx" : GVar), ("h_cx$b" : GVar), ("h_cx$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("ret_find_key" : GVar), ("h_stage" : GVar), ("h_k" : GVar), ("h_t" : GVar), ("h_e" : GVar), ("h_key" : GVar), ("h_key$b" : GVar), ("h_key$e" : GVar), ("h_el" : GVar), ("h_el$b" : GVar), ("h_el$e" : GVar)]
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
    (("main", proc [] ["t", "short", "$a", "$v"] mainBody) : PName × Proc),
    (("find_key", proc ["m", "m$b", "m$e", "key", "key$b", "key$e", "el", "el$b", "el$e"] ["eqp", "eqp$b", "eqp$e", "dl", "dl$b", "dl$e", "kl", "t", "e", "go", "r", "x", "$a", "$v", "$sp"] find_keyBody) : PName × Proc),
    (("descend", proc ["c", "c$b", "c$e", "rc", "rc$b", "rc$e"] ["t", "ok", "f", "len", "r", "bad", "$a", "$v"] descendBody) : PName × Proc),
    (("ascend", proc ["c", "c$b", "c$e", "rc", "rc$b", "rc$e"] ["t", "ok", "f", "$a", "$v"] ascendBody) : PName × Proc),
    (("step_rec", proc ["c", "c$b", "c$e", "lvl"] ["lp", "lp$b", "lp$e", "rc", "rc$b", "rc$e", "t", "ok", "e", "r", "go", "$a", "$v", "$sp"] step_recBody) : PName × Proc),
    (("step_item", proc ["c", "c$b", "c$e"] ["t", "r", "$a", "$v"] step_itemBody) : PName × Proc),
    (("pieces_begin", proc ["c", "c$b", "c$e"] ["f", "$a", "$v"] pieces_beginBody) : PName × Proc),
    (("pieces_end", proc ["c", "c$b", "c$e"] ["f", "$a", "$v"] pieces_endBody) : PName × Proc),
    (("piece_size", proc ["c", "c$b", "c$e", "offp", "offp$b", "offp$e", "lenp", "lenp$b", "lenp$e"] ["sp", "sp$b", "sp$e", "need", "f", "d", "t", "val", "x", "$a", "$v"] piece_sizeBody) : PName × Proc),
    (("take_span", proc ["c", "c$b", "c$e", "pp", "pp$b", "pp$e", "off", "k"] ["p", "p$b", "p$e", "$a", "$v"] take_spanBody) : PName × Proc),
    (("piece_get", proc ["c", "c$b", "c$e", "pp", "pp$b", "pp$e", "lenp", "lenp$b", "lenp$e"] ["offp", "offp$b", "offp$e", "e", "off", "k", "f", "$a", "$v", "$sp"] piece_getBody) : PName × Proc),
    (("visit_none", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "k"] ["$a", "$v"] visit_noneBody) : PName × Proc),
    (("visit_copy", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "k"] ["$a", "$v"] visit_copyBody) : PName × Proc),
    (("visit_cmp", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "k"] ["$a", "$v"] visit_cmpBody) : PName × Proc),
    (("walk_pieces", proc ["v", "v$b", "v$e", "buf", "buf$b", "buf$e", "blp", "blp$b", "blp$e", "resp", "resp$b", "resp$e", "nx", "nx$b", "nx$e", "fn"] [("pp" : Var), ("pp$b" : Var), ("pp$e" : Var), ("clp" : Var), ("clp$b" : Var), ("clp$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("zb" : Var), ("zb$b" : Var), ("zb$e" : Var), ("t" : Var), ("ok" : Var), ("total" : Var), ("nt" : Var), ("e" : Var), ("go" : Var), ("ck" : Var), ("bl" : Var), ("res" : Var), ("r" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] walk_piecesBody) : PName × Proc),
    (("copy_span", proc ["v", "v$b", "v$e", "buf", "buf$b", "buf$e", "blp", "blp$b", "blp$e", "nx", "nx$b", "nx$e"] ["allp", "allp$b", "allp$e", "fn", "e", "x", "$a", "$v", "$sp"] copy_spanBody) : PName × Proc),
    (("room_for", proc ["c", "c$b", "c$e", "k"] ["cx", "cx$b", "cx$e", "e", "e$b", "e$e", "p", "p$b", "p$e", "$a", "$v"] room_forBody) : PName × Proc),
    (("move_by", proc ["c", "c$b", "c$e", "k"] ["p", "p$b", "p$e", "$a", "$v"] move_byBody) : PName × Proc),
    (("copy_pos", proc ["d", "d$b", "d$e", "s", "s$b", "s$e"] ["cx", "cx$b", "cx$e", "t", "t$b", "t$e", "m", "$a", "$v"] copy_posBody) : PName × Proc),
    (("wide_arg", proc ["c", "c$b", "c$e"] ["sp", "sp$b", "sp$e", "f", "t", "x", "$a", "$v"] wide_argBody) : PName × Proc),
    (("arg_value", proc ["c", "c$b", "c$e"] ["f", "x", "$a", "$v"] arg_valueBody) : PName × Proc),
    (("take_arg", proc ["c", "c$b", "c$e"] ["sp", "sp$b", "sp$e", "v", "d", "need", "$a", "$v"] take_argBody) : PName × Proc),
    (("is_scalar_kind", proc ["t"] ["$a", "$v"] is_scalar_kindBody) : PName × Proc),
    (("load_head", proc ["c", "c$b", "c$e"] ["sp", "sp$b", "sp$e", "f", "d", "ty", "need", "x", "a", "mt", "$a", "$v"] load_headBody) : PName × Proc),
    (("load_next_nocount", proc ["c", "c$b", "c$e"] ["sp", "sp$b", "sp$e", "r", "b", "brk", "bad", "f", "t", "$a", "$v"] load_next_nocountBody) : PName × Proc),
    (("load_next", proc ["c", "c$b", "c$e"] ["t", "counts", "r", "f", "$a", "$v"] load_nextBody) : PName × Proc),
    (("step_scalar", proc ["c", "c$b", "c$e"] ["len", "t", "isstr", "f", "$a", "$v"] step_scalarBody) : PName × Proc),
    (("open_reader", proc ["buf", "buf$b", "buf$e", "size", "mode", "cx", "cx$b", "cx$e", "c", "c$b", "c$e"] ["e", "e$b", "e$e", "$a", "$v"] open_readerBody) : PName × Proc),
    (("step_flat", proc ["c", "c$b", "c$e"] ["t", "r", "$a", "$v"] step_flatBody) : PName × Proc),
    (("skip_tags", proc ["c", "c$b", "c$e"] ["t", "go", "$a", "$v"] skip_tagsBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T467
