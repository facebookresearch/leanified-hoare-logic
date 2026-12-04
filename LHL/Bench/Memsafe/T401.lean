/-
  memsafe benchmark `memsafe_401`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T401Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND OLDAP-2.8
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T401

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
   CALL "alloca" [8] ;;
   (G "h_cell" ::= G "ret_alloca" + 0 ;;
    G "h_cell$b" ::= G "ret_alloca$b" ;;
    G "h_cell$e" ::= G "ret_alloca$e") ;;
   (G "h_acc" ::= 0 ;;
    G "h_acc$b" ::= 0 ;;
    G "h_acc$e" ::= 0) ;;
   ("$v" ::= G "h_acc" ;;
    "$a" ::= G "h_cell" + 0 ;;
    ASSERT (G "h_cell$b" <=? G "h_cell" + 0 &&? G "h_cell" + 0 + 8 <=? G "h_cell$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "h_acc$b" ;;
    "mend"⟦V "$a"⟧ ::= G "h_acc$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   G "h_pos" ::= 0 ;;
   G "h_lists" ::= 0 ;;
   G "h_state" ::= 2 ;;
   WHILE (G "h_state" ==? 2 &&? G "h_pos" <? G "$n" &&? G "h_lists" <? 6) (
     ("$a" ::= G "$in" + G "h_pos" ;;
      ASSERT (G "$in$b" <=? G "$in" + G "h_pos" &&? G "$in" + G "h_pos" + 1 <=? G "$in$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     G "h_pos" ::= G "h_pos" + 1 ;;
     "c" ::= BV.band 32 (V "c") 7 ;;
     WHEN (G "$n" - G "h_pos" <? V "c") ("c" ::= G "$n" - G "h_pos") ;;
     CALL "malloc" [BV.mul 64 (BV.add 32 (V "c") 1) 8] ;;
     ("rec" ::= G "ret_malloc" + 0 ;;
      "rec$b" ::= G "ret_malloc$b" ;;
      "rec$e" ::= G "ret_malloc$e") ;;
     IF (V "rec" ==? 0) (
       G "h_state" ::= 0) (
       CALL "fill_gaps" [V "rec" + 0, V "rec$b", V "rec$e", G "$in" + G "h_pos", G "$in$b", G "$in$e", V "c"] ;;
       G "h_pos" ::= G "h_pos" + V "c" ;;
       ("$a" ::= G "h_cell" + 0 ;;
        ASSERT (G "h_cell$b" <=? G "h_cell" + 0 &&? G "h_cell" + 0 + 8 <=? G "h_cell$e") ;;
        G "h_acc" ::= A "mem" (V "$a") ;;
        G "h_acc$b" ::= A "mbase" (V "$a") ;;
        G "h_acc$e" ::= A "mend" (V "$a")) ;;
       IF (G "h_acc" ==? 0) (
         CALL "list_init" [V "c"] ;;
         (G "h_acc" ::= G "ret_list_init" + 0 ;;
          G "h_acc$b" ::= G "ret_list_init$b" ;;
          G "h_acc$e" ::= G "ret_list_init$e") ;;
         ("$v" ::= G "h_acc" ;;
          "$a" ::= G "h_cell" + 0 ;;
          ASSERT (G "h_cell$b" <=? G "h_cell" + 0 &&? G "h_cell" + 0 + 8 <=? G "h_cell$e") ;;
          "mbase"⟦V "$a"⟧ ::= G "h_acc$b" ;;
          "mend"⟦V "$a"⟧ ::= G "h_acc$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         WHEN (G "h_acc" ==? 0) (G "h_state" ::= 0)) (
         CALL "list_reserve" [G "h_cell" + 0, G "h_cell$b", G "h_cell$e", V "c"] ;;
         WHEN (G "ret_list_reserve" !=? 0) (G "h_state" ::= 1)) ;;
       WHEN (G "h_state" ==? 2) (
         ("$a" ::= G "h_cell" + 0 ;;
          ASSERT (G "h_cell$b" <=? G "h_cell" + 0 &&? G "h_cell" + 0 + 8 <=? G "h_cell$e") ;;
          G "h_acc" ::= A "mem" (V "$a") ;;
          G "h_acc$b" ::= A "mbase" (V "$a") ;;
          G "h_acc$e" ::= A "mend" (V "$a")) ;;
         CALL "list_join" [G "h_acc" + 0, G "h_acc$b", G "h_acc$e", V "rec" + 0, V "rec$b", V "rec$e"] ;;
         CALL "free" [V "rec" + 0, V "rec$b", V "rec$e"] ;;
         G "h_lists" ::= G "h_lists" + 1))) ;;
   WHEN (G "h_state" ==? 2) (
     ("$a" ::= G "h_cell" + 0 ;;
      ASSERT (G "h_cell$b" <=? G "h_cell" + 0 &&? G "h_cell" + 0 + 8 <=? G "h_cell$e") ;;
      G "h_acc" ::= A "mem" (V "$a") ;;
      G "h_acc$b" ::= A "mbase" (V "$a") ;;
      G "h_acc$e" ::= A "mend" (V "$a")) ;;
     CALL "list_drop" [G "h_acc" + 0, G "h_acc$b", G "h_acc$e"] ;;
     CALL "free" [G "$in" + 0, G "$in$b", G "$in$e"])) ;;
  G "stk_top" ::= V "$sp"

def list_initBody : Cmd :=
  CALL "malloc" [BV.mul 64 (BV.cast 64 (V "num" + 2)) 8] ;;
  ("lst" ::= G "ret_malloc" + 0 ;;
   "lst$b" ::= G "ret_malloc$b" ;;
   "lst$e" ::= G "ret_malloc$e") ;;
  WHEN (V "lst" !=? 0) (
    ("$v" ::= BV.cast 64 (V "num") ;;
     "$a" ::= V "lst" + 0 ;;
     ASSERT (V "lst$b" <=? V "lst" + 0 &&? V "lst" + 0 + 8 <=? V "lst$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("lst" ::= V "lst" + 8 ;;
     "lst$b" ::= V "lst$b" ;;
     "lst$e" ::= V "lst$e") ;;
    "$v" ::= 0 ;;
    "$a" ::= V "lst" + 0 ;;
    ASSERT (V "lst$b" <=? V "lst" + 0 &&? V "lst" + 0 + 8 <=? V "lst$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  (G "ret_list_init" ::= V "lst" + 0 ;;
   G "ret_list_init$b" ::= V "lst$b" ;;
   G "ret_list_init$e" ::= V "lst$e") ;;
  RET

def list_dropBody : Cmd :=
  WHEN (V "lst" !=? 0) (CALL "free" [V "lst" + -8, V "lst$b", V "lst$e"])

def list_reserveBody : Cmd :=
  ("$a" ::= V "lp" + 0 ;;
   ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
   "lst" ::= A "mem" (V "$a") ;;
   "lst$b" ::= A "mbase" (V "$a") ;;
   "lst$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "lst" + 0 ;;
   ASSERT (V "lst$b" <=? V "lst" + 0 &&? V "lst" + 0 + 8 <=? V "lst$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "num" ::= BV.cast 32 (V "num" + V "x") ;;
  ("$a" ::= V "lst" + -8 ;;
   ASSERT (V "lst$b" <=? V "lst" + -8 &&? V "lst" + -8 + 8 <=? V "lst$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "x" <? V "num") (
    "num" ::= BV.band 32 (BV.add 32 (BV.add 32 (V "num") (BV.udiv 32 (V "num") 4)) 258) 4294967040 ;;
    CALL "realloc" [V "lst" + -8, V "lst$b", V "lst$e", BV.mul 64 (V "num") 8] ;;
    ("lst" ::= G "ret_realloc" + 0 ;;
     "lst$b" ::= G "ret_realloc$b" ;;
     "lst$e" ::= G "ret_realloc$e") ;;
    WHEN (V "lst" ==? 0) (
      G "ret_list_reserve" ::= 12 ;;
      RET) ;;
    ("$v" ::= BV.sub 32 (V "num") 2 ;;
     "$a" ::= V "lst" + 0 ;;
     ASSERT (V "lst$b" <=? V "lst" + 0 &&? V "lst" + 0 + 8 <=? V "lst$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("lst" ::= V "lst" + 8 ;;
     "lst$b" ::= V "lst$b" ;;
     "lst$e" ::= V "lst$e") ;;
    "$v" ::= V "lst" ;;
    "$a" ::= V "lp" + 0 ;;
    ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "lst$b" ;;
    "mend"⟦V "$a"⟧ ::= V "lst$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
  G "ret_list_reserve" ::= 0 ;;
  RET

def list_joinBody : Cmd :=
  ("$a" ::= V "add" + 0 ;;
   ASSERT (V "add$b" <=? V "add" + 0 &&? V "add" + 0 + 8 <=? V "add$e") ;;
   "i" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "dst" + 0 ;;
   ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 8 <=? V "dst$e") ;;
   "j" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "k" ::= BV.add 64 (V "i") (V "j") ;;
  "sum" ::= V "k" ;;
  ("$v" ::= 18446744073709551615 ;;
   "$a" ::= V "dst" + 0 ;;
   ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 8 <=? V "dst$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "dst" + 8 * V "j" ;;
   ASSERT (V "dst$b" <=? V "dst" + 8 * V "j" &&? V "dst" + 8 * V "j" + 8 <=? V "dst$e") ;;
   "cur" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHILE (V "i" !=? 0) (
    ("$a" ::= V "add" + 8 * V "i" ;;
     ASSERT (V "add$b" <=? V "add" + 8 * V "i" &&? V "add" + 8 * V "i" + 8 <=? V "add$e") ;;
     "item" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "i" ::= BV.sub 64 (V "i") 1 ;;
    WHILE (V "cur" <? V "item") (
      ("$v" ::= V "cur" ;;
       "$a" ::= V "dst" + 8 * V "k" ;;
       ASSERT (V "dst$b" <=? V "dst" + 8 * V "k" &&? V "dst" + 8 * V "k" + 8 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      "k" ::= BV.sub 64 (V "k") 1 ;;
      "j" ::= BV.sub 64 (V "j") 1 ;;
      "$a" ::= V "dst" + 8 * V "j" ;;
      ASSERT (V "dst$b" <=? V "dst" + 8 * V "j" &&? V "dst" + 8 * V "j" + 8 <=? V "dst$e") ;;
      "cur" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= V "item" ;;
     "$a" ::= V "dst" + 8 * V "k" ;;
     ASSERT (V "dst$b" <=? V "dst" + 8 * V "k" &&? V "dst" + 8 * V "k" + 8 <=? V "dst$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "k" ::= BV.sub 64 (V "k") 1) ;;
  "$v" ::= V "sum" ;;
  "$a" ::= V "dst" + 0 ;;
  ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 8 <=? V "dst$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def fill_gapsBody : Cmd :=
  "acc" ::= 0 ;;
  "k" ::= V "cnt" ;;
  WHILE (V "k" >=? 1) (
    ("$a" ::= V "src" + (V "k" - 1) ;;
     ASSERT (V "src$b" <=? V "src" + (V "k" - 1) &&? V "src" + (V "k" - 1) + 1 <=? V "src$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    "acc" ::= BV.add 64 (V "acc") (BV.band 32 (V "b") 15) ;;
    ("$v" ::= V "acc" ;;
     "$a" ::= V "dst" + 8 * V "k" ;;
     ASSERT (V "dst$b" <=? V "dst" + 8 * V "k" &&? V "dst" + 8 * V "k" + 8 <=? V "dst$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "k" ::= V "k" - 1) ;;
  "$v" ::= V "cnt" ;;
  "$a" ::= V "dst" + 0 ;;
  ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 8 <=? V "dst$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

/-- Gathering lists into one accumulator with the library code: up to
`LISTS_MAX` descending records (count at `rec[0]`, entries after, no capacity
cell) are built from the input, each a header byte (`c = in[pos] & 7`, capped
by the bytes left) and `c` gap bytes for `fill_gaps`. The first record sizes
the accumulator with `list_init(c)`; each later one makes room with
`list_reserve(&acc, c)`; then `list_join(acc, rec)`. The accumulator pointer
is a local whose address is taken: it lives in the 8-byte stack cell
`h_cell`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_list_init" : GVar), ("ret_list_init$b" : GVar), ("ret_list_init$e" : GVar), ("ret_list_reserve" : GVar), ("h_pos" : GVar), ("h_lists" : GVar), ("h_state" : GVar), ("h_cell" : GVar), ("h_cell$b" : GVar), ("h_cell$e" : GVar), ("h_acc" : GVar), ("h_acc$b" : GVar), ("h_acc$e" : GVar)]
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
    (("main", proc [] ["rec", "rec$b", "rec$e", "c", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("list_init", proc ["num"] ["lst", "lst$b", "lst$e", "$a", "$v"] list_initBody) : PName × Proc),
    (("list_drop", proc ["lst", "lst$b", "lst$e"] ["$a", "$v"] list_dropBody) : PName × Proc),
    (("list_reserve", proc ["lp", "lp$b", "lp$e", "num"] ["lst", "lst$b", "lst$e", "x", "$a", "$v"] list_reserveBody) : PName × Proc),
    (("list_join", proc ["dst", "dst$b", "dst$e", "add", "add$b", "add$e"] ["cur", "item", "i", "j", "k", "sum", "$a", "$v"] list_joinBody) : PName × Proc),
    (("fill_gaps", proc ["dst", "dst$b", "dst$e", "src", "src$b", "src$e", "cnt"] ["acc", "k", "b", "$a", "$v"] fill_gapsBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T401
