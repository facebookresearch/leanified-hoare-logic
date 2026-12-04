/-
  memsafe benchmark `memsafe_7127`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7127Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7127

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
   IF (G "$n" <? 2) (
     G "h_kind" ::= 0) (
     G "h_kind" ::= 1 ;;
     CALL "calloc" [48, 8] ;;
     (G "h_lg" ::= G "ret_calloc" + 0 ;;
      G "h_lg$b" ::= G "ret_calloc$b" ;;
      G "h_lg$e" ::= G "ret_calloc$e") ;;
     CALL "calloc" [1, 32] ;;
     ("b" ::= G "ret_calloc" + 0 ;;
      "b$b" ::= G "ret_calloc$b" ;;
      "b$e" ::= G "ret_calloc$e") ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "cb_reserve" [V "b" + 0, V "b$b", V "b$e", 1 + V "x" % 64] ;;
     "pos" ::= 2 ;;
     ("$a" ::= G "$in" + 1 ;;
      ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     "cmax" ::= V "x" % 8 ;;
     "k" ::= 0 ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1 &&? V "pos" <? G "$n" &&? V "k" <? V "cmax") (
       ("$a" ::= G "$in" + V "pos" ;;
        ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "c" % 2 ==? 1) (
         IF (G "$n" <? V "pos" + 1 + V "c" / 2 % 16) (
           "go" ::= 0) (
           "pos" ::= V "pos" + 1 + V "c" / 2 % 16)) (
         "pos" ::= V "pos" + 1) ;;
       WHEN (V "go" ==? 1) ("k" ::= V "k" + 1)) ;;
     CALL "drive_ring" [V "b" + 0, V "b$b", V "b$e", 2, V "k"] ;;
     G "h_k" ::= G "ret_drive_ring" ;;
     (CALL "alloca" [64] ;;
      "to" ::= G "ret_alloca" + 0 ;;
      "to$b" ::= G "ret_alloca$b" ;;
      "to$e" ::= G "ret_alloca$e") ;;
     (CALL "alloca" [32] ;;
      "ls" ::= G "ret_alloca" + 0 ;;
      "ls$b" ::= G "ret_alloca$b" ;;
      "ls$e" ::= G "ret_alloca$e") ;;
     (G "h_to" ::= V "to" + 0 ;;
      G "h_to$b" ::= V "to$b" ;;
      G "h_to$e" ::= V "to$e") ;;
     (G "h_lens" ::= V "ls" + 0 ;;
      G "h_lens$b" ::= V "ls$b" ;;
      G "h_lens$e" ::= V "ls$e") ;;
     "j" ::= 0 ;;
     WHILE (V "pos" + 2 <=? G "$n" &&? V "j" <? 8) (
       ("$a" ::= V "b" + 0 ;;
        ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
        "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$a" ::= G "$in" + V "pos" ;;
        ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "off" ::= V "x" % (V "cc" + 1) ;;
       ("$a" ::= G "$in" + (V "pos" + 1) ;;
        ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1) &&? G "$in" + (V "pos" + 1) + 1 <=? G "$in$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "len" ::= V "x" % (V "cc" - V "off" + 1) ;;
       IF (V "len" ==? 0) (CALL "malloc" [1]) (CALL "malloc" [V "len"]) ;;
       ("t" ::= G "ret_malloc" + 0 ;;
        "t$b" ::= G "ret_malloc$b" ;;
        "t$e" ::= G "ret_malloc$e") ;;
       ("$v" ::= V "t" ;;
        "$a" ::= V "to" + 8 * V "j" ;;
        ASSERT (V "to$b" <=? V "to" + 8 * V "j" &&? V "to" + 8 * V "j" + 8 <=? V "to$e") ;;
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
       ("$a" ::= V "to" + 8 * V "j" ;;
        ASSERT (V "to$b" <=? V "to" + 8 * V "j" &&? V "to" + 8 * V "j" + 8 <=? V "to$e") ;;
        "t" ::= A "mem" (V "$a") ;;
        "t$b" ::= A "mbase" (V "$a") ;;
        "t$e" ::= A "mend" (V "$a")) ;;
       CALL "cb_read" [V "b" + 0, V "b$b", V "b$e", V "off", V "len", V "t" + 0, V "t$b", V "t$e"] ;;
       ("$v" ::= V "len" ;;
        "$a" ::= V "ls" + 4 * V "j" ;;
        ASSERT (V "ls$b" <=? V "ls" + 4 * V "j" &&? V "ls" + 4 * V "j" + 4 <=? V "ls$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       "pos" ::= V "pos" + 2 ;;
       "j" ::= V "j" + 1) ;;
     G "h_j" ::= V "j" ;;
     CALL "cb_free" [V "b" + 0, V "b$b", V "b$e"])) ;;
  G "stk_top" ::= V "$sp"

def cb_reserveBody : Cmd :=
  WHEN (V "size" >? 4294967295) FAIL ;;
  ("$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  CALL "g_resize" [V "d" + 0, V "d$b", V "d$e", V "size"] ;;
  ("p" ::= G "ret_g_resize" + 0 ;;
   "p$b" ::= G "ret_g_resize$b" ;;
   "p$e" ::= G "ret_g_resize$e") ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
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
  ("$v" ::= V "p" ;;
   "$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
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
  ("$v" ::= V "p" ;;
   "$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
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
  ("$v" ::= 0 ;;
   "$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= BV.cast 32 (V "size") ;;
  "$a" ::= V "b" + 4 ;;
  ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def g_resizeBody : Cmd :=
  WHEN (V "sz" ==? 0) (
    CALL "free" [V "p" + 0, V "p$b", V "p$e"] ;;
    (G "ret_g_resize" ::= 0 ;;
     G "ret_g_resize$b" ::= 0 ;;
     G "ret_g_resize$e" ::= 0) ;;
    RET) ;;
  CALL "realloc" [V "p" + 0, V "p$b", V "p$e", V "sz"] ;;
  ("r" ::= G "ret_realloc" + 0 ;;
   "r$b" ::= G "ret_realloc$b" ;;
   "r$e" ::= G "ret_realloc$e") ;;
  WHEN (V "r" ==? 0) STOP ;;
  (G "ret_g_resize" ::= V "r" + 0 ;;
   G "ret_g_resize$b" ::= V "r$b" ;;
   G "ret_g_resize$e" ::= V "r$e") ;;
  RET

def drive_ringBody : Cmd :=
  "k" ::= 0 ;;
  "go" ::= 1 ;;
  CALL "calloc" [1, 96] ;;
  ("m" ::= G "ret_calloc" + 0 ;;
   "m$b" ::= G "ret_calloc$b" ;;
   "m$e" ::= G "ret_calloc$e") ;;
  WHILE (V "go" ==? 1 &&? V "pos" <? G "$n" &&? V "k" <? V "cmax") (
    ("$a" ::= G "$in" + V "pos" ;;
     ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" % 2 ==? 1) (
      "w" ::= V "c" / 2 % 16 ;;
      IF (G "$n" <? V "pos" + 1 + V "w") (
        "go" ::= 0) (
        ("$a" ::= V "b" + 4 ;;
         ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
         "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$a" ::= V "b" + 0 ;;
         ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
         "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "sp" ::= BV.sub 32 (V "dl") (V "cc") ;;
        WHEN (V "sp" <? V "w") (
          ("$a" ::= V "b" + 4 ;;
           ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
           "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          ("$a" ::= V "b" + 0 ;;
           ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
           "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          "w" ::= BV.sub 32 (V "dl") (V "cc")) ;;
        IF (V "w" ==? 0) (CALL "malloc" [1]) (CALL "malloc" [V "w"]) ;;
        ("md" ::= G "ret_malloc" + 0 ;;
         "md$b" ::= G "ret_malloc$b" ;;
         "md$e" ::= G "ret_malloc$e") ;;
        ("$v" ::= V "md" ;;
         "$a" ::= V "m" + 48 ;;
         ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "md$b" ;;
         "mend"⟦V "$a"⟧ ::= V "md$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        ("$a" ::= V "m" + 48 ;;
         ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
         "md" ::= A "mem" (V "$a") ;;
         "md$b" ::= A "mbase" (V "$a") ;;
         "md$e" ::= A "mend" (V "$a")) ;;
        ("x" ::= G "$in" + (V "pos" + 1) ;;
         "x$b" ::= G "$in$b" ;;
         "x$e" ::= G "$in$e") ;;
        CALL "memcpy" [V "md" + 0, V "md$b", V "md$e", V "x" + 0, V "x$b", V "x$e", V "w"] ;;
        ("$v" ::= V "w" ;;
         "$a" ::= V "m" + 56 ;;
         ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        CALL "cb_put" [V "b" + 0, V "b$b", V "b$e", V "m" + 0, V "m$b", V "m$e"] ;;
        "r" ::= V "w" ;;
        "pos" ::= V "pos" + 1 + V "c" / 2 % 16)) (
      CALL "cb_drop" [V "b" + 0, V "b$b", V "b$e", V "c" / 2] ;;
      "r" ::= G "ret_cb_drop" ;;
      "pos" ::= V "pos" + 1) ;;
    WHEN (V "go" ==? 1) (
      ("$v" ::= V "r" ;;
       "$a" ::= G "h_lg" + 32 * V "k" ;;
       ASSERT (G "h_lg$b" <=? G "h_lg" + 32 * V "k" &&? G "h_lg" + 32 * V "k" + 8 <=? G "h_lg$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$a" ::= V "b" + 0 ;;
       ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
       "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      ("$v" ::= V "cc" ;;
       "$a" ::= G "h_lg" + (32 * V "k" + 8) ;;
       ASSERT (G "h_lg$b" <=? G "h_lg" + (32 * V "k" + 8) &&? G "h_lg" + (32 * V "k" + 8) + 8 <=? G "h_lg$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$a" ::= V "b" + 16 ;;
       ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
       "x" ::= A "mem" (V "$a") ;;
       "x$b" ::= A "mbase" (V "$a") ;;
       "x$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "b" + 24 ;;
       ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
       "y" ::= A "mem" (V "$a") ;;
       "y$b" ::= A "mbase" (V "$a") ;;
       "y$e" ::= A "mend" (V "$a")) ;;
      ("$v" ::= V "x" - V "y" ;;
       "$a" ::= G "h_lg" + (32 * V "k" + 16) ;;
       ASSERT (G "h_lg$b" <=? G "h_lg" + (32 * V "k" + 16) &&? G "h_lg" + (32 * V "k" + 16) + 8 <=? G "h_lg$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$a" ::= V "b" + 8 ;;
       ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
       "x" ::= A "mem" (V "$a") ;;
       "x$b" ::= A "mbase" (V "$a") ;;
       "x$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "b" + 24 ;;
       ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
       "y" ::= A "mem" (V "$a") ;;
       "y$b" ::= A "mbase" (V "$a") ;;
       "y$e" ::= A "mend" (V "$a")) ;;
      ("$v" ::= V "x" - V "y" ;;
       "$a" ::= G "h_lg" + (32 * V "k" + 24) ;;
       ASSERT (G "h_lg$b" <=? G "h_lg" + (32 * V "k" + 24) &&? G "h_lg" + (32 * V "k" + 24) + 8 <=? G "h_lg$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      "k" ::= V "k" + 1)) ;;
  G "ret_drive_ring" ::= V "k" ;;
  RET

def cb_putBody : Cmd :=
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "len" >=? 2147483648) ("len" ::= V "len" - 4294967296)) ;;
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
   "w" ::= A "mem" (V "$a") ;;
   "w$b" ::= A "mbase" (V "$a") ;;
   "w$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "r" ::= A "mem" (V "$a") ;;
   "r$b" ::= A "mbase" (V "$a") ;;
   "r$e" ::= A "mend" (V "$a")) ;;
  IF (V "w" <? V "r") (
    ("$a" ::= V "b" + 16 ;;
     ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
     "r" ::= A "mem" (V "$a") ;;
     "r$b" ::= A "mbase" (V "$a") ;;
     "r$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "b" + 8 ;;
     ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
     "w" ::= A "mem" (V "$a") ;;
     "w$b" ::= A "mbase" (V "$a") ;;
     "w$e" ::= A "mend" (V "$a")) ;;
    "k" ::= V "r" - V "w" ;;
    WHEN (V "len" <? V "k") ("k" ::= V "len") ;;
    ("$a" ::= V "b" + 8 ;;
     ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
     "w" ::= A "mem" (V "$a") ;;
     "w$b" ::= A "mbase" (V "$a") ;;
     "w$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "md" ::= A "mem" (V "$a") ;;
     "md$b" ::= A "mbase" (V "$a") ;;
     "md$e" ::= A "mend" (V "$a")) ;;
    CALL "memcpy" [V "w" + 0, V "w$b", V "w$e", V "md" + 0, V "md$b", V "md$e", V "k"]) (
    ("$a" ::= V "b" + 24 ;;
     ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "b" + 4 ;;
     ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
     "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$a" ::= V "b" + 8 ;;
     ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
     "w" ::= A "mem" (V "$a") ;;
     "w$b" ::= A "mbase" (V "$a") ;;
     "w$e" ::= A "mend" (V "$a")) ;;
    "k" ::= V "d" + V "dl" - V "w" ;;
    WHEN (V "len" <? V "k") ("k" ::= V "len") ;;
    ("$a" ::= V "b" + 8 ;;
     ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
     "w" ::= A "mem" (V "$a") ;;
     "w$b" ::= A "mbase" (V "$a") ;;
     "w$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "md" ::= A "mem" (V "$a") ;;
     "md$b" ::= A "mbase" (V "$a") ;;
     "md$e" ::= A "mend" (V "$a")) ;;
    CALL "memcpy" [V "w" + 0, V "w$b", V "w$e", V "md" + 0, V "md$b", V "md$e", V "k"] ;;
    "len" ::= V "len" - V "k" ;;
    WHEN (V "len" !=? 0) (
      ("$a" ::= V "b" + 16 ;;
       ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
       "r" ::= A "mem" (V "$a") ;;
       "r$b" ::= A "mbase" (V "$a") ;;
       "r$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "b" + 24 ;;
       ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
       "d" ::= A "mem" (V "$a") ;;
       "d$b" ::= A "mbase" (V "$a") ;;
       "d$e" ::= A "mend" (V "$a")) ;;
      "k2" ::= V "r" - V "d" ;;
      WHEN (V "len" <? V "k2") ("k2" ::= V "len") ;;
      ("$a" ::= V "b" + 24 ;;
       ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
       "d" ::= A "mem" (V "$a") ;;
       "d$b" ::= A "mbase" (V "$a") ;;
       "d$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "m" + 48 ;;
       ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
       "md" ::= A "mem" (V "$a") ;;
       "md$b" ::= A "mbase" (V "$a") ;;
       "md$e" ::= A "mend" (V "$a")) ;;
      ("md" ::= V "md" + V "k" ;;
       "md$b" ::= V "md$b" ;;
       "md$e" ::= V "md$e") ;;
      CALL "memcpy" [V "d" + 0, V "d$b", V "d$e", V "md" + 0, V "md$b", V "md$e", V "k2"] ;;
      "k" ::= V "k" + V "k2")) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
   "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= BV.add 32 (V "cc") (BV.cast 32 (V "k")) ;;
   "$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
   "w" ::= A "mem" (V "$a") ;;
   "w$b" ::= A "mbase" (V "$a") ;;
   "w$e" ::= A "mend" (V "$a")) ;;
  ("w" ::= V "w" + V "k" ;;
   "w$b" ::= V "w$b" ;;
   "w$e" ::= V "w$e") ;;
  ("$v" ::= V "w" ;;
   "$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "w$b" ;;
   "mend"⟦V "$a"⟧ ::= V "w$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
   "w" ::= A "mem" (V "$a") ;;
   "w$b" ::= A "mbase" (V "$a") ;;
   "w$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 4 ;;
   ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "d" + V "dl" <=? V "w") (
    ("$a" ::= V "b" + 8 ;;
     ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
     "w" ::= A "mem" (V "$a") ;;
     "w$b" ::= A "mbase" (V "$a") ;;
     "w$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "b" + 4 ;;
     ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
     "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("w" ::= V "w" + -V "dl" ;;
     "w$b" ::= V "w$b" ;;
     "w$e" ::= V "w$e") ;;
    "$v" ::= V "w" ;;
    "$a" ::= V "b" + 8 ;;
    ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "w$b" ;;
    "mend"⟦V "$a"⟧ ::= V "w$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP)

def cb_dropBody : Cmd :=
  ("$a" ::= V "b" + 4 ;;
   ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "lim" ::= BV.udiv 32 (V "dl") 2 ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
   "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
   "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "cc" <? V "num") (
    ("$a" ::= V "b" + 0 ;;
     ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
     "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "num" ::= V "cc") ;;
  WHEN (V "num" >? 4294967295) FAIL ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
   "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= BV.sub 32 (V "cc") (BV.cast 32 (V "num")) ;;
   "$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "r" ::= A "mem" (V "$a") ;;
   "r$b" ::= A "mbase" (V "$a") ;;
   "r$e" ::= A "mend" (V "$a")) ;;
  ("r" ::= V "r" + V "num" ;;
   "r$b" ::= V "r$b" ;;
   "r$e" ::= V "r$e") ;;
  ("$v" ::= V "r" ;;
   "$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "r$b" ;;
   "mend"⟦V "$a"⟧ ::= V "r$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "r" ::= A "mem" (V "$a") ;;
   "r$b" ::= A "mbase" (V "$a") ;;
   "r$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 4 ;;
   ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "d" + V "dl" <=? V "r") (
    ("$a" ::= V "b" + 16 ;;
     ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
     "r" ::= A "mem" (V "$a") ;;
     "r$b" ::= A "mbase" (V "$a") ;;
     "r$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "b" + 4 ;;
     ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
     "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("r" ::= V "r" + -V "dl" ;;
     "r$b" ::= V "r$b" ;;
     "r$e" ::= V "r$e") ;;
    "$v" ::= V "r" ;;
    "$a" ::= V "b" + 16 ;;
    ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "r$b" ;;
    "mend"⟦V "$a"⟧ ::= V "r$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
   "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "cc" <? V "lim") (
    ("$a" ::= V "b" + 0 ;;
     ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
     "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "lim" <=? BV.add 64 (V "cc") (V "num")) (
      G "ret_cb_drop" ::= 1 ;;
      RET)) ;;
  G "ret_cb_drop" ::= 0 ;;
  RET

def cb_readBody : Cmd :=
  ("$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 4 ;;
   ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("re" ::= V "d" + V "dl" ;;
   "re$b" ::= V "d$b" ;;
   "re$e" ::= V "d$e") ;;
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
   "w" ::= A "mem" (V "$a") ;;
   "w$b" ::= A "mbase" (V "$a") ;;
   "w$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "r" ::= A "mem" (V "$a") ;;
   "r$b" ::= A "mbase" (V "$a") ;;
   "r$e" ::= A "mend" (V "$a")) ;;
  "pd" ::= V "w" - V "r" ;;
  WHEN (V "pd" <? 0) (
    ("$a" ::= V "b" + 4 ;;
     ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
     "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "pd" ::= V "pd" + V "dl") ;;
  "bad" ::= 0 ;;
  "c1" ::= 0 ;;
  "c2" ::= 0 ;;
  WHEN (V "pd" ==? 0) (
    ("$a" ::= V "b" + 0 ;;
     ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
     "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "cc" !=? 0) (
      ("$a" ::= V "b" + 0 ;;
       ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
       "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      ("$a" ::= V "b" + 4 ;;
       ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
       "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "cc" !=? V "dl") ("c1" ::= 1))) ;;
  IF (V "c1" ==? 1) (
    "bad" ::= 1) (
    WHEN (V "pd" !=? 0) (
      ("$a" ::= V "b" + 0 ;;
       ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
       "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "pd" !=? V "cc") ("c2" ::= 1)) ;;
    IF (V "c2" ==? 1) (
      "bad" ::= 1) (
      ("$a" ::= V "b" + 0 ;;
       ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 4 <=? V "b$e") ;;
       "cc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "cc" <? BV.add 64 (V "len") (V "off")) ("bad" ::= 1))) ;;
  WHEN (V "bad" ==? 1) FAIL ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "r" ::= A "mem" (V "$a") ;;
   "r$b" ::= A "mbase" (V "$a") ;;
   "r$e" ::= A "mend" (V "$a")) ;;
  ("fr" ::= V "r" + V "off" ;;
   "fr$b" ::= V "r$b" ;;
   "fr$e" ::= V "r$e") ;;
  WHEN (V "re" <=? V "fr") (
    ("$a" ::= V "b" + 4 ;;
     ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 4 <=? V "b$e") ;;
     "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "fr" ::= V "fr" + -V "dl" ;;
    "fr$b" ::= V "fr$b" ;;
    "fr$e" ::= V "fr$e") ;;
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
   "w" ::= A "mem" (V "$a") ;;
   "w$b" ::= A "mbase" (V "$a") ;;
   "w$e" ::= A "mend" (V "$a")) ;;
  IF (V "fr" <? V "w") (
    CALL "memcpy" [V "to" + 0, V "to$b", V "to$e", V "fr" + 0, V "fr$b", V "fr$e", V "len"]) (
    IF (V "len" <? V "re" - V "fr") ("nr" ::= V "len") ("nr" ::= V "re" - V "fr") ;;
    CALL "memcpy" [V "to" + 0, V "to$b", V "to$e", V "fr" + 0, V "fr$b", V "fr$e", V "nr"] ;;
    WHEN (V "nr" <? V "len") (
      ("t2" ::= V "to" + V "nr" ;;
       "t2$b" ::= V "to$b" ;;
       "t2$e" ::= V "to$e") ;;
      ("$a" ::= V "b" + 24 ;;
       ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
       "d" ::= A "mem" (V "$a") ;;
       "d$b" ::= A "mbase" (V "$a") ;;
       "d$e" ::= A "mend" (V "$a")) ;;
      CALL "memcpy" [V "t2" + 0, V "t2$b", V "t2$e", V "d" + 0, V "d$b", V "d$e", V "len" - V "nr"]))

def cb_freeBody : Cmd :=
  ("$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  CALL "free" [V "d" + 0, V "d$b", V "d$e"]

/-- Copies out of a circular byte buffer (`cb_read` of the library code).
The harness reserves `1 + in[0] % 64` bytes, runs the first `in[1] % 8`
commands of the input from `in[2]` (`drive_ring`), then for each following
byte pair copies `len` bytes from offset `off` past the read position (both
reduced to the queued bytes) into a fresh buffer of `len` bytes, at most 8
copies, kept in two stack arrays (`h_to`, `h_lens`). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_cb_reserve" : GVar), ("ret_g_resize" : GVar), ("ret_g_resize$b" : GVar), ("ret_g_resize$e" : GVar), ("ret_drive_ring" : GVar), ("ret_cb_put" : GVar), ("ret_cb_drop" : GVar), ("ret_cb_read" : GVar), ("ret_cb_free" : GVar), ("h_kind" : GVar), ("h_k" : GVar), ("h_j" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar), ("h_to" : GVar), ("h_to$b" : GVar), ("h_to$e" : GVar), ("h_lens" : GVar), ("h_lens$b" : GVar), ("h_lens$e" : GVar)]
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
    (("main", proc [] [("x" : Var), ("pos" : Var), ("cmax" : Var), ("k" : Var), ("c" : Var), ("go" : Var), ("j" : Var), ("cc" : Var), ("off" : Var), ("len" : Var), ("b" : Var), ("b$b" : Var), ("b$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("to" : Var), ("to$b" : Var), ("to$e" : Var), ("ls" : Var), ("ls$b" : Var), ("ls$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] mainBody) : PName × Proc),
    (("cb_reserve", proc ["b", "b$b", "b$e", "size"] ["d", "d$b", "d$e", "p", "p$b", "p$e", "$a", "$v"] cb_reserveBody) : PName × Proc),
    (("g_resize", proc ["p", "p$b", "p$e", "sz"] ["r", "r$b", "r$e", "$a", "$v"] g_resizeBody) : PName × Proc),
    (("drive_ring", proc ["b", "b$b", "b$e", "pos", "cmax"] [("k" : Var), ("c" : Var), ("w" : Var), ("r" : Var), ("go" : Var), ("dl" : Var), ("cc" : Var), ("sp" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("md" : Var), ("md$b" : Var), ("md$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("$a" : Var), ("$v" : Var)] drive_ringBody) : PName × Proc),
    (("cb_put", proc ["b", "b$b", "b$e", "m", "m$b", "m$e"] [("len" : Var), ("k" : Var), ("k2" : Var), ("dl" : Var), ("cc" : Var), ("w" : Var), ("w$b" : Var), ("w$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("md" : Var), ("md$b" : Var), ("md$e" : Var), ("$a" : Var), ("$v" : Var)] cb_putBody) : PName × Proc),
    (("cb_drop", proc ["b", "b$b", "b$e", "num"] ["lim", "dl", "cc", "r", "r$b", "r$e", "d", "d$b", "d$e", "$a", "$v"] cb_dropBody) : PName × Proc),
    (("cb_read", proc ["b", "b$b", "b$e", "off", "len", "to", "to$b", "to$e"] [("dl" : Var), ("pd" : Var), ("cc" : Var), ("nr" : Var), ("bad" : Var), ("c1" : Var), ("c2" : Var), ("re" : Var), ("re$b" : Var), ("re$e" : Var), ("w" : Var), ("w$b" : Var), ("w$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("fr" : Var), ("fr$b" : Var), ("fr$e" : Var), ("t2" : Var), ("t2$b" : Var), ("t2$e" : Var), ("$a" : Var), ("$v" : Var)] cb_readBody) : PName × Proc),
    (("cb_free", proc ["b", "b$b", "b$e"] ["d", "d$b", "d$e", "$a", "$v"] cb_freeBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T7127
