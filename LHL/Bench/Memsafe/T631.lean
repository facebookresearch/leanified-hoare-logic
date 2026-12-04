/-
  memsafe benchmark `memsafe_631`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T631Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T631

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
  WHEN (G "$n" >? 0) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "h_num" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "malloc" [12] ;;
    (G "h_st" ::= G "ret_malloc" + 0 ;;
     G "h_st$b" ::= G "ret_malloc$b" ;;
     G "h_st$e" ::= G "ret_malloc$e") ;;
    (CALL "malloc" [BV.mul 64 (V "h_num") 20] ;;
     G "h_slots" ::= G "ret_malloc" + 0 ;;
     G "h_slots$b" ::= G "ret_malloc$b" ;;
     G "h_slots$e" ::= G "ret_malloc$e") ;;
    CALL "reset_scanner" [G "h_st" + 0, G "h_st$b", G "h_st$e"] ;;
    CALL "scan_text" [G "h_st" + 0, G "h_st$b", G "h_st$e", G "$in" + 1, G "$in$b", G "$in$e", G "$n" - 1, G "h_slots" + 0, G "h_slots$b", G "h_slots$e", V "h_num"])

def reset_scannerBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "st" + 4 ;;
   ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= -1 ;;
  "$a" ::= V "st" + 8 ;;
  ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def set_slotBody : Cmd :=
  ("$v" ::= V "kind" ;;
   "$a" ::= V "slot" + 0 ;;
   ASSERT (V "slot$b" <=? V "slot" + 0 &&? V "slot" + 0 + 4 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "beg" ;;
   "$a" ::= V "slot" + 4 ;;
   ASSERT (V "slot$b" <=? V "slot" + 4 &&? V "slot" + 4 + 4 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "fin" ;;
   "$a" ::= V "slot" + 8 ;;
   ASSERT (V "slot$b" <=? V "slot" + 8 &&? V "slot" + 8 + 4 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "slot" + 12 ;;
  ASSERT (V "slot$b" <=? V "slot" + 12 &&? V "slot" + 12 + 4 <=? V "slot$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def take_slotBody : Cmd :=
  ("$a" ::= V "st" + 4 ;;
   ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "n_slots" <=? V "k") (
    (G "ret_take_slot" ::= 0 ;;
     G "ret_take_slot$b" ::= 0 ;;
     G "ret_take_slot$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "st" + 4 ;;
   ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= BV.add 32 (V "k") 1 ;;
   "$a" ::= V "st" + 4 ;;
   ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("slot" ::= V "slots" + 20 * V "k" ;;
   "slot$b" ::= V "slots$b" ;;
   "slot$e" ::= V "slots$e") ;;
  ("$v" ::= -1 ;;
   "$a" ::= V "slot" + 8 ;;
   ASSERT (V "slot$b" <=? V "slot" + 8 &&? V "slot" + 8 + 4 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= -1 ;;
   "$a" ::= V "slot" + 4 ;;
   ASSERT (V "slot$b" <=? V "slot" + 4 &&? V "slot" + 4 + 4 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "slot" + 12 ;;
   ASSERT (V "slot$b" <=? V "slot" + 12 &&? V "slot" + 12 + 4 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= -1 ;;
   "$a" ::= V "slot" + 16 ;;
   ASSERT (V "slot$b" <=? V "slot" + 16 &&? V "slot" + 16 + 4 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (G "ret_take_slot" ::= V "slot" + 0 ;;
   G "ret_take_slot$b" ::= V "slot$b" ;;
   G "ret_take_slot$e" ::= V "slot$e") ;;
  RET

def scan_quotedBody : Cmd :=
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
   "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "beg" ::= V "p" ;;
  WHEN (V "beg" >=? 2147483648) ("beg" ::= V "beg" - 4294967296) ;;
  (("$a" ::= V "st" + 0 ;;
    ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
    "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "$v" ::= BV.add 32 (V "p") 1 ;;
   "$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("go" ::= 0 ;;
   ("$a" ::= V "st" + 0 ;;
    ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
    "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "p" <? V "n_text") (
     (("$a" ::= V "text" + V "p" ;;
       ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
       "c0" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c0" >=? 128) ("c0" ::= V "c0" - 256)) ;;
     WHEN (V "c0" !=? 0) ("go" ::= 1))) ;;
  WHILE (V "go" ==? 1) (
    (("$a" ::= V "st" + 0 ;;
      ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
      "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$a" ::= V "text" + V "p" ;;
      ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
    WHEN (V "c" ==? 34) (
      WHEN (V "slots" ==? 0) (
        G "ret_scan_quoted" ::= 0 ;;
        RET) ;;
      CALL "take_slot" [V "st" + 0, V "st$b", V "st$e", V "slots" + 0, V "slots$b", V "slots$e", V "n_slots"] ;;
      ("slot" ::= G "ret_take_slot" + 0 ;;
       "slot$b" ::= G "ret_take_slot$b" ;;
       "slot$e" ::= G "ret_take_slot$e") ;;
      WHEN (V "slot" ==? 0) (
        ("$v" ::= BV.cast 32 (V "beg") ;;
         "$a" ::= V "st" + 0 ;;
         ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        G "ret_scan_quoted" ::= -1 ;;
        RET) ;;
      ("$a" ::= V "st" + 0 ;;
       ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
       "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "e" ::= V "p" ;;
      WHEN (V "e" >=? 2147483648) ("e" ::= V "e" - 4294967296) ;;
      CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 4, V "beg" + 1, V "e"] ;;
      (("$a" ::= V "st" + 8 ;;
        ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
        "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
      ("$v" ::= V "u" ;;
       "$a" ::= V "slot" + 16 ;;
       ASSERT (V "slot$b" <=? V "slot" + 16 &&? V "slot" + 16 + 4 <=? V "slot$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      G "ret_scan_quoted" ::= 0 ;;
      RET) ;;
    WHEN (V "c" ==? 92) (
      ("$a" ::= V "st" + 0 ;;
       ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
       "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (BV.add 32 (V "p") 1 <? V "n_text") (
        (("$a" ::= V "st" + 0 ;;
          ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
          "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         "$v" ::= BV.add 32 (V "p") 1 ;;
         "$a" ::= V "st" + 0 ;;
         ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        (("$a" ::= V "st" + 0 ;;
          ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
          "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         ("$a" ::= V "text" + V "p" ;;
          ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
          "d" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "d" >=? 128) ("d" ::= V "d" - 256)) ;;
        IF (V "d" ==? 34 ||? (V "d" ==? 47 ||? (V "d" ==? 92 ||? (V "d" ==? 98 ||? (V "d" ==? 102 ||? (V "d" ==? 114 ||? (V "d" ==? 110 ||? V "d" ==? 116))))))) (
          SKIP) (
          IF (V "d" ==? 117) (
            (("$a" ::= V "st" + 0 ;;
              ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
              "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             "$v" ::= BV.add 32 (V "p") 1 ;;
             "$a" ::= V "st" + 0 ;;
             ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            "i" ::= 0 ;;
            "go2" ::= 0 ;;
            WHEN (V "i" <? 4) (
              "go2" ::= 0 ;;
              ("$a" ::= V "st" + 0 ;;
               ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
               "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              WHEN (V "p" <? V "n_text") (
                (("$a" ::= V "text" + V "p" ;;
                  ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
                  "c0" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "c0" >=? 128) ("c0" ::= V "c0" - 256)) ;;
                WHEN (V "c0" !=? 0) ("go2" ::= 1))) ;;
            WHILE (V "go2" ==? 1) (
              ("ok" ::= 0 ;;
               (("$a" ::= V "st" + 0 ;;
                 ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
                 "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                ("$a" ::= V "text" + V "p" ;;
                 ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
                 "d" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "d" >=? 128) ("d" ::= V "d" - 256)) ;;
               WHEN (V "d" >=? 48) (
                 (("$a" ::= V "st" + 0 ;;
                   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
                   "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                  ("$a" ::= V "text" + V "p" ;;
                   ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
                   "d" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "d" >=? 128) ("d" ::= V "d" - 256)) ;;
                 WHEN (V "d" <=? 57) ("ok" ::= 1)) ;;
               WHEN (V "ok" ==? 0) (
                 (("$a" ::= V "st" + 0 ;;
                   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
                   "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                  ("$a" ::= V "text" + V "p" ;;
                   ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
                   "d" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "d" >=? 128) ("d" ::= V "d" - 256)) ;;
                 WHEN (V "d" >=? 65) (
                   (("$a" ::= V "st" + 0 ;;
                     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
                     "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                    ("$a" ::= V "text" + V "p" ;;
                     ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
                     "d" ::= A "mem" (V "$a") + 256 * 0) ;;
                    WHEN (V "d" >=? 128) ("d" ::= V "d" - 256)) ;;
                   WHEN (V "d" <=? 70) ("ok" ::= 1))) ;;
               WHEN (V "ok" ==? 0) (
                 (("$a" ::= V "st" + 0 ;;
                   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
                   "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                  ("$a" ::= V "text" + V "p" ;;
                   ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
                   "d" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "d" >=? 128) ("d" ::= V "d" - 256)) ;;
                 WHEN (V "d" >=? 97) (
                   (("$a" ::= V "st" + 0 ;;
                     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
                     "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                    ("$a" ::= V "text" + V "p" ;;
                     ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
                     "d" ::= A "mem" (V "$a") + 256 * 0) ;;
                    WHEN (V "d" >=? 128) ("d" ::= V "d" - 256)) ;;
                   WHEN (V "d" <=? 102) ("ok" ::= 1)))) ;;
              WHEN (V "ok" ==? 0) (
                ("$v" ::= BV.cast 32 (V "beg") ;;
                 "$a" ::= V "st" + 0 ;;
                 ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                 "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                 SKIP) ;;
                G "ret_scan_quoted" ::= -2 ;;
                RET) ;;
              (("$a" ::= V "st" + 0 ;;
                ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
                "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               "$v" ::= BV.add 32 (V "p") 1 ;;
               "$a" ::= V "st" + 0 ;;
               ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               SKIP) ;;
              "i" ::= V "i" + 1 ;;
              "go2" ::= 0 ;;
              WHEN (V "i" <? 4) (
                "go2" ::= 0 ;;
                ("$a" ::= V "st" + 0 ;;
                 ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
                 "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                WHEN (V "p" <? V "n_text") (
                  (("$a" ::= V "text" + V "p" ;;
                    ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
                    "c0" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "c0" >=? 128) ("c0" ::= V "c0" - 256)) ;;
                  WHEN (V "c0" !=? 0) ("go2" ::= 1)))) ;;
            ("$a" ::= V "st" + 0 ;;
             ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
             "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            "$v" ::= BV.sub 32 (V "p") 1 ;;
            "$a" ::= V "st" + 0 ;;
            ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP) (
            ("$v" ::= BV.cast 32 (V "beg") ;;
             "$a" ::= V "st" + 0 ;;
             ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            G "ret_scan_quoted" ::= -2 ;;
            RET)))) ;;
    (("$a" ::= V "st" + 0 ;;
      ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
      "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "$v" ::= BV.add 32 (V "p") 1 ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "go" ::= 0 ;;
    ("$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
     "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "p" <? V "n_text") (
      (("$a" ::= V "text" + V "p" ;;
        ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
        "c0" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c0" >=? 128) ("c0" ::= V "c0" - 256)) ;;
      WHEN (V "c0" !=? 0) ("go" ::= 1))) ;;
  ("$v" ::= BV.cast 32 (V "beg") ;;
   "$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_scan_quoted" ::= -3 ;;
  RET

def scan_bareBody : Cmd :=
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
   "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "beg" ::= V "p" ;;
  WHEN (V "beg" >=? 2147483648) ("beg" ::= V "beg" - 4294967296) ;;
  "fd" ::= 0 ;;
  ("go" ::= 0 ;;
   ("$a" ::= V "st" + 0 ;;
    ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
    "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "p" <? V "n_text") (
     (("$a" ::= V "text" + V "p" ;;
       ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
       "c0" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c0" >=? 128) ("c0" ::= V "c0" - 256)) ;;
     WHEN (V "c0" !=? 0) ("go" ::= 1))) ;;
  WHILE (V "go" ==? 1) (
    (("$a" ::= V "st" + 0 ;;
      ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
      "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$a" ::= V "text" + V "p" ;;
      ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
    IF (V "c" ==? 9 ||? (V "c" ==? 13 ||? (V "c" ==? 10 ||? (V "c" ==? 32 ||? (V "c" ==? 44 ||? (V "c" ==? 93 ||? V "c" ==? 125)))))) (
      "fd" ::= 1 ;;
      "go" ::= 0) (
      (("$a" ::= V "st" + 0 ;;
        ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
        "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$a" ::= V "text" + V "p" ;;
        ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
      IF (V "c" <? 32) (
        ("$v" ::= BV.cast 32 (V "beg") ;;
         "$a" ::= V "st" + 0 ;;
         ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        G "ret_scan_bare" ::= -2 ;;
        RET) (
        (("$a" ::= V "st" + 0 ;;
          ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
          "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         ("$a" ::= V "text" + V "p" ;;
          ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
        WHEN (V "c" >=? 127) (
          ("$v" ::= BV.cast 32 (V "beg") ;;
           "$a" ::= V "st" + 0 ;;
           ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          G "ret_scan_bare" ::= -2 ;;
          RET)) ;;
      (("$a" ::= V "st" + 0 ;;
        ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
        "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "$v" ::= BV.add 32 (V "p") 1 ;;
       "$a" ::= V "st" + 0 ;;
       ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      "go" ::= 0 ;;
      ("$a" ::= V "st" + 0 ;;
       ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
       "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "p" <? V "n_text") (
        (("$a" ::= V "text" + V "p" ;;
          ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
          "c0" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c0" >=? 128) ("c0" ::= V "c0" - 256)) ;;
        WHEN (V "c0" !=? 0) ("go" ::= 1)))) ;;
  WHEN (V "fd" ==? 0) (
    ("$v" ::= BV.cast 32 (V "beg") ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_scan_bare" ::= -3 ;;
    RET) ;;
  WHEN (V "slots" ==? 0) (
    (("$a" ::= V "st" + 0 ;;
      ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
      "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "$v" ::= BV.sub 32 (V "p") 1 ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_scan_bare" ::= 0 ;;
    RET) ;;
  CALL "take_slot" [V "st" + 0, V "st$b", V "st$e", V "slots" + 0, V "slots$b", V "slots$e", V "n_slots"] ;;
  ("slot" ::= G "ret_take_slot" + 0 ;;
   "slot$b" ::= G "ret_take_slot$b" ;;
   "slot$e" ::= G "ret_take_slot$e") ;;
  WHEN (V "slot" ==? 0) (
    ("$v" ::= BV.cast 32 (V "beg") ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_scan_bare" ::= -1 ;;
    RET) ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
   "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "e" ::= V "p" ;;
  WHEN (V "e" >=? 2147483648) ("e" ::= V "e" - 4294967296) ;;
  CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 8, V "beg", V "e"] ;;
  (("$a" ::= V "st" + 8 ;;
    ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
    "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
  ("$v" ::= V "u" ;;
   "$a" ::= V "slot" + 16 ;;
   ASSERT (V "slot$b" <=? V "slot" + 16 &&? V "slot" + 16 + 4 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (("$a" ::= V "st" + 0 ;;
    ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
    "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "$v" ::= BV.sub 32 (V "p") 1 ;;
   "$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_scan_bare" ::= 0 ;;
  RET

def scan_textBody : Cmd :=
  ("$a" ::= V "st" + 4 ;;
   ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "seen" ::= V "k" ;;
  WHEN (V "seen" >=? 2147483648) ("seen" ::= V "seen" - 4294967296) ;;
  ("go" ::= 0 ;;
   ("$a" ::= V "st" + 0 ;;
    ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
    "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "p" <? V "n_text") (
     (("$a" ::= V "text" + V "p" ;;
       ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
       "c0" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c0" >=? 128) ("c0" ::= V "c0" - 256)) ;;
     WHEN (V "c0" !=? 0) ("go" ::= 1))) ;;
  WHILE (V "go" ==? 1) (
    (("$a" ::= V "st" + 0 ;;
      ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
      "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$a" ::= V "text" + V "p" ;;
      ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
    IF (V "c" ==? 123 ||? V "c" ==? 91) (
      "seen" ::= V "seen" + 1 ;;
      WHEN (V "slots" !=? 0) (
        CALL "take_slot" [V "st" + 0, V "st$b", V "st$e", V "slots" + 0, V "slots$b", V "slots$e", V "n_slots"] ;;
        ("cur" ::= G "ret_take_slot" + 0 ;;
         "cur$b" ::= G "ret_take_slot$b" ;;
         "cur$e" ::= G "ret_take_slot$e") ;;
        WHEN (V "cur" ==? 0) (
          G "ret_scan_text" ::= -1 ;;
          RET) ;;
        (("$a" ::= V "st" + 8 ;;
          ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
          "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
        WHEN (V "u" !=? -1) (
          ((("$a" ::= V "st" + 8 ;;
             ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
             "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
           "t" ::= V "slots" + 20 * V "u" ;;
           "t$b" ::= V "slots$b" ;;
           "t$e" ::= V "slots$e") ;;
          ("$a" ::= V "t" + 0 ;;
           ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 4 <=? V "t$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHEN (V "x" ==? 1) (
            G "ret_scan_text" ::= -2 ;;
            RET) ;;
          ((("$a" ::= V "t" + 12 ;;
             ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
             "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
           "$v" ::= V "sz" + 1 ;;
           "$a" ::= V "t" + 12 ;;
           ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          (("$a" ::= V "st" + 8 ;;
            ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
            "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
          "$v" ::= V "u" ;;
          "$a" ::= V "cur" + 16 ;;
          ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 4 <=? V "cur$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
        IF (V "c" ==? 123) (
          "$v" ::= 1 ;;
          "$a" ::= V "cur" + 0 ;;
          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 4 <=? V "cur$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) (
          "$v" ::= 2 ;;
          "$a" ::= V "cur" + 0 ;;
          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 4 <=? V "cur$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
        ("$a" ::= V "st" + 0 ;;
         ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
         "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$v" ::= V "p" ;;
         "$a" ::= V "cur" + 4 ;;
         ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 4 <=? V "cur$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        ("$a" ::= V "st" + 4 ;;
         ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
         "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "$v" ::= BV.sub 32 (V "k") 1 ;;
        "$a" ::= V "st" + 8 ;;
        ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP)) (
      IF (V "c" ==? 125 ||? V "c" ==? 93) (
        WHEN (V "slots" !=? 0) (
          IF (V "c" ==? 125) ("kind" ::= 1) ("kind" ::= 2) ;;
          ("$a" ::= V "st" + 4 ;;
           ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHEN (V "k" <? 1) (
            G "ret_scan_text" ::= -2 ;;
            RET) ;;
          ("$a" ::= V "st" + 4 ;;
           ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
           "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          ("cur" ::= V "slots" + 20 * BV.sub 32 (V "k") 1 ;;
           "cur$b" ::= V "slots$b" ;;
           "cur$e" ::= V "slots$e") ;;
          "brk" ::= 0 ;;
          WHILE (V "brk" ==? 0) (
            "ok" ::= 0 ;;
            (("$a" ::= V "cur" + 4 ;;
              ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 4 <=? V "cur$e") ;;
              "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
            WHEN (V "x" !=? -1) (
              (("$a" ::= V "cur" + 8 ;;
                ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 4 <=? V "cur$e") ;;
                "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
              WHEN (V "x" ==? -1) ("ok" ::= 1)) ;;
            IF (V "ok" ==? 1) (
              ("$a" ::= V "cur" + 0 ;;
               ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 4 <=? V "cur$e") ;;
               "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              WHEN (V "x" !=? V "kind") (
                G "ret_scan_text" ::= -2 ;;
                RET) ;;
              ("$a" ::= V "st" + 0 ;;
               ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
               "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              ("$v" ::= BV.add 32 (V "p") 1 ;;
               "$a" ::= V "cur" + 8 ;;
               ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 4 <=? V "cur$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               SKIP) ;;
              (("$a" ::= V "cur" + 16 ;;
                ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 4 <=? V "cur$e") ;;
                "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
              ("$v" ::= V "x" ;;
               "$a" ::= V "st" + 8 ;;
               ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
               "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
               SKIP) ;;
              "brk" ::= 1) (
              (("$a" ::= V "cur" + 16 ;;
                ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 4 <=? V "cur$e") ;;
                "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
              IF (V "x" ==? -1) (
                ("$a" ::= V "cur" + 0 ;;
                 ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 4 <=? V "cur$e") ;;
                 "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                IF (V "x" !=? V "kind") (
                  G "ret_scan_text" ::= -2 ;;
                  RET) (
                  (("$a" ::= V "st" + 8 ;;
                    ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                    "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
                  WHEN (V "u" ==? -1) (
                    G "ret_scan_text" ::= -2 ;;
                    RET)) ;;
                "brk" ::= 1) (
                (("$a" ::= V "cur" + 16 ;;
                  ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 4 <=? V "cur$e") ;;
                  "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                 WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
                "cur" ::= V "slots" + 20 * V "x" ;;
                "cur$b" ::= V "slots$b" ;;
                "cur$e" ::= V "slots$e"))))) (
        IF (V "c" ==? 34) (
          CALL "scan_quoted" [V "st" + 0, V "st$b", V "st$e", V "text" + 0, V "text$b", V "text$e", V "n_text", V "slots" + 0, V "slots$b", V "slots$e", V "n_slots"] ;;
          "r" ::= G "ret_scan_quoted" ;;
          WHEN (V "r" <? 0) (
            G "ret_scan_text" ::= V "r" ;;
            RET) ;;
          "seen" ::= V "seen" + 1 ;;
          (("$a" ::= V "st" + 8 ;;
            ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
            "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
          WHEN (V "u" !=? -1 &&? V "slots" !=? 0) (
            ((("$a" ::= V "st" + 8 ;;
               ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
               "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
             "t" ::= V "slots" + 20 * V "u" ;;
             "t$b" ::= V "slots$b" ;;
             "t$e" ::= V "slots$e") ;;
            (("$a" ::= V "t" + 12 ;;
              ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
              "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
            "$v" ::= V "sz" + 1 ;;
            "$a" ::= V "t" + 12 ;;
            ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP)) (
          IF (V "c" ==? 9 ||? (V "c" ==? 13 ||? (V "c" ==? 10 ||? V "c" ==? 32))) (
            SKIP) (
            IF (V "c" ==? 58) (
              ("$a" ::= V "st" + 4 ;;
               ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
               "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              "$v" ::= BV.sub 32 (V "k") 1 ;;
              "$a" ::= V "st" + 8 ;;
              ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              SKIP) (
              IF (V "c" ==? 44) (
                "ok" ::= 0 ;;
                WHEN (V "slots" !=? 0) (
                  (("$a" ::= V "st" + 8 ;;
                    ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                    "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
                  WHEN (V "u" !=? -1) (
                    (("$a" ::= V "st" + 8 ;;
                      ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                      "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
                    ("$a" ::= V "slots" + (20 * V "u" + 0) ;;
                     ASSERT (V "slots$b" <=? V "slots" + (20 * V "u" + 0) &&? V "slots" + (20 * V "u" + 0) + 4 <=? V "slots$e") ;;
                     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                    WHEN (V "x" !=? 2) (
                      (("$a" ::= V "st" + 8 ;;
                        ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                        "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                       WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
                      ("$a" ::= V "slots" + (20 * V "u" + 0) ;;
                       ASSERT (V "slots$b" <=? V "slots" + (20 * V "u" + 0) &&? V "slots" + (20 * V "u" + 0) + 4 <=? V "slots$e") ;;
                       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                      WHEN (V "x" !=? 1) ("ok" ::= 1)))) ;;
                WHEN (V "ok" ==? 1) (
                  (("$a" ::= V "st" + 8 ;;
                    ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                    "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
                  (("$a" ::= V "slots" + (20 * V "u" + 16) ;;
                    ASSERT (V "slots$b" <=? V "slots" + (20 * V "u" + 16) &&? V "slots" + (20 * V "u" + 16) + 4 <=? V "slots$e") ;;
                    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
                  "$v" ::= V "x" ;;
                  "$a" ::= V "st" + 8 ;;
                  ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  SKIP)) (
                IF (V "c" ==? 45 ||? (V "c" ==? 48 ||? (V "c" ==? 49 ||? (V "c" ==? 50 ||? (V "c" ==? 51 ||? (V "c" ==? 52 ||? (V "c" ==? 53 ||? (V "c" ==? 54 ||? (V "c" ==? 55 ||? (V "c" ==? 56 ||? (V "c" ==? 57 ||? (V "c" ==? 116 ||? (V "c" ==? 102 ||? V "c" ==? 110))))))))))))) (
                  WHEN (V "slots" !=? 0) (
                    (("$a" ::= V "st" + 8 ;;
                      ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                      "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
                    WHEN (V "u" !=? -1) (
                      ((("$a" ::= V "st" + 8 ;;
                         ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                         "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                        WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
                       "t" ::= V "slots" + 20 * V "u" ;;
                       "t$b" ::= V "slots$b" ;;
                       "t$e" ::= V "slots$e") ;;
                      ("$a" ::= V "t" + 0 ;;
                       ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 4 <=? V "t$e") ;;
                       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                      IF (V "x" ==? 1) (
                        G "ret_scan_text" ::= -2 ;;
                        RET) (
                        ("$a" ::= V "t" + 0 ;;
                         ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 4 <=? V "t$e") ;;
                         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                        WHEN (V "x" ==? 4) (
                          (("$a" ::= V "t" + 12 ;;
                            ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
                            "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                           WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
                          WHEN (V "sz" !=? 0) (
                            G "ret_scan_text" ::= -2 ;;
                            RET))))) ;;
                  CALL "scan_bare" [V "st" + 0, V "st$b", V "st$e", V "text" + 0, V "text$b", V "text$e", V "n_text", V "slots" + 0, V "slots$b", V "slots$e", V "n_slots"] ;;
                  "r" ::= G "ret_scan_bare" ;;
                  WHEN (V "r" <? 0) (
                    G "ret_scan_text" ::= V "r" ;;
                    RET) ;;
                  "seen" ::= V "seen" + 1 ;;
                  (("$a" ::= V "st" + 8 ;;
                    ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                    "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
                  WHEN (V "u" !=? -1 &&? V "slots" !=? 0) (
                    ((("$a" ::= V "st" + 8 ;;
                       ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 4 <=? V "st$e") ;;
                       "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                      WHEN (V "u" >=? 2147483648) ("u" ::= V "u" - 4294967296)) ;;
                     "t" ::= V "slots" + 20 * V "u" ;;
                     "t$b" ::= V "slots$b" ;;
                     "t$e" ::= V "slots$e") ;;
                    (("$a" ::= V "t" + 12 ;;
                      ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
                      "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
                    "$v" ::= V "sz" + 1 ;;
                    "$a" ::= V "t" + 12 ;;
                    ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    SKIP)) (
                  G "ret_scan_text" ::= -2 ;;
                  RET))))))) ;;
    (("$a" ::= V "st" + 0 ;;
      ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
      "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "$v" ::= BV.add 32 (V "p") 1 ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "go" ::= 0 ;;
    ("$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 4 <=? V "st$e") ;;
     "p" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "p" <? V "n_text") (
      (("$a" ::= V "text" + V "p" ;;
        ASSERT (V "text$b" <=? V "text" + V "p" &&? V "text" + V "p" + 1 <=? V "text$e") ;;
        "c0" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c0" >=? 128) ("c0" ::= V "c0" - 256)) ;;
      WHEN (V "c0" !=? 0) ("go" ::= 1))) ;;
  WHEN (V "slots" !=? 0) (
    (("$a" ::= V "st" + 4 ;;
      ASSERT (V "st$b" <=? V "st" + 4 &&? V "st" + 4 + 4 <=? V "st$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "i" ::= BV.sub 32 (V "k") 1 ;;
     WHEN (V "i" >=? 2147483648) ("i" ::= V "i" - 4294967296)) ;;
    WHILE (V "i" >=? 0) (
      (("$a" ::= V "slots" + (20 * V "i" + 4) ;;
        ASSERT (V "slots$b" <=? V "slots" + (20 * V "i" + 4) &&? V "slots" + (20 * V "i" + 4) + 4 <=? V "slots$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
      WHEN (V "x" !=? -1) (
        (("$a" ::= V "slots" + (20 * V "i" + 8) ;;
          ASSERT (V "slots$b" <=? V "slots" + (20 * V "i" + 8) &&? V "slots" + (20 * V "i" + 8) + 4 <=? V "slots$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
        WHEN (V "x" ==? -1) (
          G "ret_scan_text" ::= -3 ;;
          RET)) ;;
      "i" ::= V "i" - 1)) ;;
  G "ret_scan_text" ::= V "seen" ;;
  RET

/-- A one-pass scanner of nested bracketed text into an array of slots, with 20-byte slots linked to
their enclosing slot, called once on a fresh scanner state with a slot array
of as many slots as the first input byte says; the rest of the input is the
text. A closing bracket walks the links up from the last slot taken.

Unquoted items are restricted: one may start only with `-`, a digit, `t`, `f`
or `n`, may not be a key of a map, nor follow a quoted key that already has
its value, and must be followed by a delimiter (a blank, a comma or a closing
bracket) before the end of the text. A map or sequence may not be a key. Any
other byte outside a quoted item is malformed.

A `return` inside a loop is `RETURN` (it leaves the procedure). `goto` out of
the unquoted-item loop and `break` out of the walk set a flag (`fd`, `brk`)
that ends the loop; the walk's `for (;;)` is a loop on `brk`. A `switch` is an
`IF` chain over the byte read once (`c`). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_scan_text" : GVar), ("ret_scan_quoted" : GVar), ("ret_scan_bare" : GVar), ("ret_take_slot" : GVar), ("ret_take_slot$b" : GVar), ("ret_take_slot$e" : GVar), ("h_st" : GVar), ("h_st$b" : GVar), ("h_st$e" : GVar), ("h_slots" : GVar), ("h_slots$b" : GVar), ("h_slots$e" : GVar)]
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
    (("main", proc [] ["h_num", "$a", "$v"] mainBody) : PName × Proc),
    (("reset_scanner", proc ["st", "st$b", "st$e"] ["$a", "$v"] reset_scannerBody) : PName × Proc),
    (("set_slot", proc ["slot", "slot$b", "slot$e", "kind", "beg", "fin"] ["$a", "$v"] set_slotBody) : PName × Proc),
    (("take_slot", proc ["st", "st$b", "st$e", "slots", "slots$b", "slots$e", "n_slots"] ["k", "slot", "slot$b", "slot$e", "$a", "$v"] take_slotBody) : PName × Proc),
    (("scan_quoted", proc ["st", "st$b", "st$e", "text", "text$b", "text$e", "n_text", "slots", "slots$b", "slots$e", "n_slots"] ["beg", "e", "p", "c0", "go", "go2", "c", "d", "i", "ok", "u", "slot", "slot$b", "slot$e", "$a", "$v"] scan_quotedBody) : PName × Proc),
    (("scan_bare", proc ["st", "st$b", "st$e", "text", "text$b", "text$e", "n_text", "slots", "slots$b", "slots$e", "n_slots"] ["beg", "e", "p", "c0", "go", "c", "fd", "u", "slot", "slot$b", "slot$e", "$a", "$v"] scan_bareBody) : PName × Proc),
    (("scan_text", proc ["st", "st$b", "st$e", "text", "text$b", "text$e", "n_text", "slots", "slots$b", "slots$e", "n_slots"] [("r" : Var), ("i" : Var), ("seen" : Var), ("c" : Var), ("kind" : Var), ("k" : Var), ("u" : Var), ("x" : Var), ("sz" : Var), ("p" : Var), ("c0" : Var), ("go" : Var), ("brk" : Var), ("ok" : Var), ("cur" : Var), ("cur$b" : Var), ("cur$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("$a" : Var), ("$v" : Var)] scan_textBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `8192` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 8192 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T631
