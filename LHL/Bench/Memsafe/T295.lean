/-
  memsafe benchmark `memsafe_295`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T295Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T295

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
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_sel" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "malloc" [24] ;;
    (G "h_rec" ::= G "ret_malloc" + 0 ;;
     G "h_rec$b" ::= G "ret_malloc$b" ;;
     G "h_rec$e" ::= G "ret_malloc$e") ;;
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     G "h_b0" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + 2 ;;
     ASSERT (G "$in$b" <=? G "$in" + 2 &&? G "$in" + 2 + 1 <=? G "$in$e") ;;
     G "h_b1" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + 3 ;;
     ASSERT (G "$in$b" <=? G "$in" + 3 &&? G "$in" + 3 + 1 <=? G "$in$e") ;;
     G "h_b2" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + 4 ;;
     ASSERT (G "$in$b" <=? G "$in" + 4 &&? G "$in" + 4 + 1 <=? G "$in$e") ;;
     G "h_b3" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= BV.bor 32 (BV.bor 32 (G "h_b0") (BV.shl 32 (G "h_b1") 8)) (BV.bor 32 (BV.shl 32 (G "h_b2") 16) (BV.shl 32 (G "h_b3") 24)) ;;
     "$a" ::= G "h_rec" + 20 ;;
     ASSERT (G "h_rec$b" <=? G "h_rec" + 20 &&? G "h_rec" + 20 + 4 <=? G "h_rec$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= BV.cast 32 (BV.sub 64 (G "$n") 5) ;;
     "$a" ::= G "h_rec" + 16 ;;
     ASSERT (G "h_rec$b" <=? G "h_rec" + 16 &&? G "h_rec" + 16 + 4 <=? G "h_rec$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    (G "h_pkt" ::= G "$in" + 5 ;;
     G "h_pkt$b" ::= G "$in$b" ;;
     G "h_pkt$e" ::= G "$in$e") ;;
    IF (BV.band 8 (G "h_sel") 1 !=? 0) (
      CALL "reorder_cooked_b" [G "h_rec" + 0, G "h_rec$b", G "h_rec$e", G "h_pkt" + 0, G "h_pkt$b", G "h_pkt$e"]) (
      CALL "reorder_cooked_a" [G "h_rec" + 0, G "h_rec$b", G "h_rec$e", G "h_pkt" + 0, G "h_pkt$b", G "h_pkt$e"]))

def reorder_cooked_aBody : Cmd :=
  ("$a" ::= V "rec" + 16 ;;
   ASSERT (V "rec$b" <=? V "rec" + 16 &&? V "rec" + 16 + 4 <=? V "rec$e") ;;
   "got" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$a" ::= V "rec" + 20 ;;
   ASSERT (V "rec$b" <=? V "rec" + 20 &&? V "rec" + 20 + 4 <=? V "rec$e") ;;
   "orig" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "got" <? 16 ||? V "orig" <? 16) RET ;;
  (("$a" ::= V "pkt" + 14 ;;
    ASSERT (V "pkt$b" <=? V "pkt" + 14 &&? V "pkt" + 14 + 2 <=? V "pkt$e") ;;
    "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "w" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "w") 255) 8) (BV.lshr 16 (V "w") 8)) ;;
  CALL "reorder_ids" [V "w", BV.sub 32 (V "got") 16, BV.sub 32 (V "orig") 16, V "pkt" + 16, V "pkt$b", V "pkt$e"]

def reorder_cooked_bBody : Cmd :=
  ("$a" ::= V "rec" + 16 ;;
   ASSERT (V "rec$b" <=? V "rec" + 16 &&? V "rec" + 16 + 4 <=? V "rec$e") ;;
   "got" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$a" ::= V "rec" + 20 ;;
   ASSERT (V "rec$b" <=? V "rec" + 20 &&? V "rec" + 20 + 4 <=? V "rec$e") ;;
   "orig" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "got" <? 20 ||? V "orig" <? 20) RET ;;
  (("$a" ::= V "pkt" + 0 ;;
    ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 2 <=? V "pkt$e") ;;
    "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "w" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "w") 255) 8) (BV.lshr 16 (V "w") 8)) ;;
  CALL "reorder_ids" [V "w", BV.sub 32 (V "got") 20, BV.sub 32 (V "orig") 20, V "pkt" + 20, V "pkt$b", V "pkt$e"]

def reorder_idsBody : Cmd :=
  IF (V "kind" ==? 12 ||? V "kind" ==? 13) (
    WHEN (V "got" <? 4 ||? V "orig" <? 4) RET ;;
    (("$a" ::= V "pkt" + 0 ;;
      ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
      "r0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$a" ::= V "pkt" + 0 ;;
      ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
      "r1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$a" ::= V "pkt" + 0 ;;
      ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
      "r2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$a" ::= V "pkt" + 0 ;;
      ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
      "r3" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     SKIP) ;;
    "$v" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 0 (BV.shl 32 (BV.band 32 (V "r0") 255) 24)) (BV.shl 32 (BV.band 32 (V "r1") 65280) 8)) (BV.lshr 32 (BV.band 32 (V "r2") 16711680) 8)) (BV.lshr 32 (BV.band 32 (V "r3") 4278190080) 24) ;;
    "$a" ::= V "pkt" + 0 ;;
    ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    WHEN (V "kind" ==? 14) (
      WHEN (V "got" <? 4 ||? V "orig" <? 4) RET ;;
      ((("$a" ::= V "pkt" + 0 ;;
         ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
         "r0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$a" ::= V "pkt" + 0 ;;
         ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
         "r1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$a" ::= V "pkt" + 0 ;;
         ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
         "r2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$a" ::= V "pkt" + 0 ;;
         ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
         "r3" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        SKIP) ;;
       "$v" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 0 (BV.shl 32 (BV.band 32 (V "r0") 255) 24)) (BV.shl 32 (BV.band 32 (V "r1") 65280) 8)) (BV.lshr 32 (BV.band 32 (V "r2") 16711680) 8)) (BV.lshr 32 (BV.band 32 (V "r3") 4278190080) 24) ;;
       "$a" ::= V "pkt" + 0 ;;
       ASSERT (V "pkt$b" <=? V "pkt" + 0 &&? V "pkt" + 0 + 4 <=? V "pkt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      WHEN (V "got" <? 8 ||? V "orig" <? 8) RET ;;
      ((("$a" ::= V "pkt" + 6 ;;
         ASSERT (V "pkt$b" <=? V "pkt" + 6 &&? V "pkt" + 6 + 2 <=? V "pkt$e") ;;
         "r0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= V "pkt" + 6 ;;
         ASSERT (V "pkt$b" <=? V "pkt" + 6 &&? V "pkt" + 6 + 2 <=? V "pkt$e") ;;
         "r1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        SKIP) ;;
       "$v" ::= BV.bor 16 (BV.bor 16 0 (BV.shl 16 (BV.band 16 (V "r0") 255) 8)) (BV.lshr 16 (BV.band 16 (V "r1") 65280) 8) ;;
       "$a" ::= V "pkt" + 6 ;;
       ASSERT (V "pkt$b" <=? V "pkt" + 6 &&? V "pkt" + 6 + 2 <=? V "pkt$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      WHEN (V "got" <? 12 ||? V "orig" <? 12) RET ;;
      (("$a" ::= V "pkt" + 8 ;;
        ASSERT (V "pkt$b" <=? V "pkt" + 8 &&? V "pkt" + 8 + 4 <=? V "pkt$e") ;;
        "r0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$a" ::= V "pkt" + 8 ;;
        ASSERT (V "pkt$b" <=? V "pkt" + 8 &&? V "pkt" + 8 + 4 <=? V "pkt$e") ;;
        "r1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$a" ::= V "pkt" + 8 ;;
        ASSERT (V "pkt$b" <=? V "pkt" + 8 &&? V "pkt" + 8 + 4 <=? V "pkt$e") ;;
        "r2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$a" ::= V "pkt" + 8 ;;
        ASSERT (V "pkt$b" <=? V "pkt" + 8 &&? V "pkt" + 8 + 4 <=? V "pkt$e") ;;
        "r3" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       SKIP) ;;
      "$v" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 0 (BV.shl 32 (BV.band 32 (V "r0") 255) 24)) (BV.shl 32 (BV.band 32 (V "r1") 65280) 8)) (BV.lshr 32 (BV.band 32 (V "r2") 16711680) 8)) (BV.lshr 32 (BV.band 32 (V "r3") 4278190080) 24) ;;
      "$a" ::= V "pkt" + 8 ;;
      ASSERT (V "pkt$b" <=? V "pkt" + 8 &&? V "pkt" + 8 + 4 <=? V "pkt$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP))

/-- The byte reorderings of the two cooked headers of the library code on a frame from
the input (`loadRec`): `reorder_cooked_b` when the selector byte is odd,
`reorder_cooked_a` when it is even. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_sat_add" : GVar), ("ret_is_stream_done" : GVar), ("ret_full_hdr_len" : GVar), ("ret_len_suspect" : GVar), ("ret_stream_span" : GVar), ("h_short" : GVar), ("h_sel" : GVar), ("h_b0" : GVar), ("h_b1" : GVar), ("h_b2" : GVar), ("h_b3" : GVar), ("h_rec" : GVar), ("h_rec$b" : GVar), ("h_rec$e" : GVar), ("h_pkt" : GVar), ("h_pkt$b" : GVar), ("h_pkt$e" : GVar)]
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
    ("main", proc [] ["$a", "$v"] mainBody),
    ("reorder_cooked_a", proc ["rec", "rec$b", "rec$e", "pkt", "pkt$b", "pkt$e"] ["got", "orig", "w", "$a", "$v"] reorder_cooked_aBody),
    ("reorder_cooked_b", proc ["rec", "rec$b", "rec$e", "pkt", "pkt$b", "pkt$e"] ["got", "orig", "w", "$a", "$v"] reorder_cooked_bBody),
    ("reorder_ids", proc ["kind", "got", "orig", "pkt", "pkt$b", "pkt$e"] ["r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "$a", "$v"] reorder_idsBody)]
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

end LHL.Bench.Memsafe.T295
