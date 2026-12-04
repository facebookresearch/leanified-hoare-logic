/-
  memsafe benchmark `memsafe_012`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T012Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T012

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
   (CALL "galloc" [24] ;;
    (G "g_alloc" ::= G "ret_galloc" + 0 ;;
     G "g_alloc$b" ::= G "ret_galloc$b" ;;
     G "g_alloc$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_alloc" + 0 ;;
     ASSERT (G "g_alloc$b" <=? G "g_alloc" + 0 &&? G "g_alloc" + 0 + 8 <=? G "g_alloc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_alloc" + 8 ;;
     ASSERT (G "g_alloc$b" <=? G "g_alloc" + 8 &&? G "g_alloc" + 8 + 8 <=? G "g_alloc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "$v" ::= 3 ;;
    "$a" ::= G "g_alloc" + 16 ;;
    ASSERT (G "g_alloc$b" <=? G "g_alloc" + 16 &&? G "g_alloc" + 16 + 8 <=? G "g_alloc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   (CALL "alloca" [56] ;;
    (G "h_buffer" ::= G "ret_alloca" + 0 ;;
     G "h_buffer$b" ::= G "ret_alloca$b" ;;
     G "h_buffer$e" ::= G "ret_alloca$e") ;;
    ("t" ::= 0 ;;
     "t$b" ::= 0 ;;
     "t$e" ::= 0) ;;
    ("$v" ::= V "t" ;;
     "$a" ::= G "h_buffer" + 0 ;;
     ASSERT (G "h_buffer$b" <=? G "h_buffer" + 0 &&? G "h_buffer" + 0 + 8 <=? G "h_buffer$e") ;;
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
    ("$v" ::= 0 ;;
     "$a" ::= G "h_buffer" + 8 ;;
     ASSERT (G "h_buffer$b" <=? G "h_buffer" + 8 &&? G "h_buffer" + 8 + 8 <=? G "h_buffer$e") ;;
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
     "$a" ::= G "h_buffer" + 16 ;;
     ASSERT (G "h_buffer$b" <=? G "h_buffer" + 16 &&? G "h_buffer" + 16 + 8 <=? G "h_buffer$e") ;;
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
     "$a" ::= G "h_buffer" + 24 ;;
     ASSERT (G "h_buffer$b" <=? G "h_buffer" + 24 &&? G "h_buffer" + 24 + 8 <=? G "h_buffer$e") ;;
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
     "$a" ::= G "h_buffer" + 32 ;;
     ASSERT (G "h_buffer$b" <=? G "h_buffer" + 32 &&? G "h_buffer" + 32 + 8 <=? G "h_buffer$e") ;;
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
     "$a" ::= G "h_buffer" + 40 ;;
     ASSERT (G "h_buffer$b" <=? G "h_buffer" + 40 &&? G "h_buffer" + 40 + 8 <=? G "h_buffer$e") ;;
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
    "$a" ::= G "h_buffer" + 48 ;;
    ASSERT (G "h_buffer$b" <=? G "h_buffer" + 48 &&? G "h_buffer" + 48 + 8 <=? G "h_buffer$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= G "$in" ;;
    "$a" ::= G "h_buffer" + 0 ;;
    ASSERT (G "h_buffer$b" <=? G "h_buffer" + 0 &&? G "h_buffer" + 0 + 8 <=? G "h_buffer$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "$in$b" ;;
    "mend"⟦V "$a"⟧ ::= G "$in$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$v" ::= G "$n" ;;
    "$a" ::= G "h_buffer" + 8 ;;
    ASSERT (G "h_buffer$b" <=? G "h_buffer" + 8 &&? G "h_buffer" + 8 + 8 <=? G "h_buffer$e") ;;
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
    "$a" ::= G "h_buffer" + 16 ;;
    ASSERT (G "h_buffer$b" <=? G "h_buffer" + 16 &&? G "h_buffer" + 16 + 8 <=? G "h_buffer$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   (("$a" ::= G "g_alloc" + 0 ;;
     ASSERT (G "g_alloc$b" <=? G "g_alloc" + 0 &&? G "g_alloc" + 0 + 8 <=? G "g_alloc$e") ;;
     "hk" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= V "hk" ;;
     "$a" ::= G "h_buffer" + 32 ;;
     ASSERT (G "h_buffer$b" <=? G "h_buffer" + 32 &&? G "h_buffer" + 32 + 8 <=? G "h_buffer$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$a" ::= G "g_alloc" + 8 ;;
     ASSERT (G "g_alloc$b" <=? G "g_alloc" + 8 &&? G "g_alloc" + 8 + 8 <=? G "g_alloc$e") ;;
     "hk" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= V "hk" ;;
     "$a" ::= G "h_buffer" + (32 + 8) ;;
     ASSERT (G "h_buffer$b" <=? G "h_buffer" + (32 + 8) &&? G "h_buffer" + (32 + 8) + 8 <=? G "h_buffer$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$a" ::= G "g_alloc" + 16 ;;
     ASSERT (G "g_alloc$b" <=? G "g_alloc" + 16 &&? G "g_alloc" + 16 + 8 <=? G "g_alloc$e") ;;
     "hk" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "$v" ::= V "hk" ;;
    "$a" ::= G "h_buffer" + (32 + 16) ;;
    ASSERT (G "h_buffer$b" <=? G "h_buffer" + (32 + 16) &&? G "h_buffer" + (32 + 16) + 8 <=? G "h_buffer$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "fresh_node" [G "g_alloc" + 0, G "g_alloc$b", G "g_alloc$e"] ;;
   (G "h_item" ::= G "ret_fresh_node" + 0 ;;
    G "h_item$b" ::= G "ret_fresh_node$b" ;;
    G "h_item$e" ::= G "ret_fresh_node$e") ;;
   IF (G "h_item" ==? 0) (
     G "h_state" ::= 0) (
     (("$a" ::= G "h_buffer" + 16 ;;
       ASSERT (G "h_buffer$b" <=? G "h_buffer" + 16 &&? G "h_buffer" + 16 + 8 <=? G "h_buffer$e") ;;
       "off" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$a" ::= G "h_buffer" + 8 ;;
       ASSERT (G "h_buffer$b" <=? G "h_buffer" + 8 &&? G "h_buffer" + 8 + 8 <=? G "h_buffer$e") ;;
       "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      IF (BV.add 64 (V "off") 0 <? V "len") (G "h_state" ::= 1) (G "h_state" ::= 0)) ;;
     IF (G "h_state" ==? 0) (
       G "h_state" ::= 1) (
       G "h_state" ::= 2 ;;
       CALL "read_quoted" [G "h_item" + 0, G "h_item$b", G "h_item$e", G "h_buffer" + 0, G "h_buffer$b", G "h_buffer$e"]))) ;;
  G "stk_top" ::= V "$sp"

def fresh_nodeBody : Cmd :=
  ("$a" ::= V "hooks" + 0 ;;
   ASSERT (V "hooks$b" <=? V "hooks" + 0 &&? V "hooks" + 0 + 8 <=? V "hooks$e") ;;
   "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "malloc" [64] ;;
  ("node" ::= G "ret_malloc" + 0 ;;
   "node$b" ::= G "ret_malloc$b" ;;
   "node$e" ::= G "ret_malloc$e") ;;
  WHEN (V "node" !=? 0) (CALL "memset" [V "node" + 0, V "node$b", V "node$e", 0, 64]) ;;
  (G "ret_fresh_node" ::= V "node" + 0 ;;
   G "ret_fresh_node$b" ::= V "node$b" ;;
   G "ret_fresh_node$e" ::= V "node$e") ;;
  RET

def read_hexBody : Cmd :=
  "h" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 4) (
    ("f" ::= 0 ;;
     ("$a" ::= V "input" + V "i" ;;
      ASSERT (V "input$b" <=? V "input" + V "i" &&? V "input" + V "i" + 1 <=? V "input$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" >=? 48) (
       ("$a" ::= V "input" + V "i" ;;
        ASSERT (V "input$b" <=? V "input" + V "i" &&? V "input" + V "i" + 1 <=? V "input$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c" <=? 57) ("f" ::= 1))) ;;
    IF (V "f" ==? 1) (
      ("$a" ::= V "input" + V "i" ;;
       ASSERT (V "input$b" <=? V "input" + V "i" &&? V "input" + V "i" + 1 <=? V "input$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      "h" ::= BV.add 32 (V "h") (BV.sub 32 (V "c") 48)) (
      ("f" ::= 0 ;;
       ("$a" ::= V "input" + V "i" ;;
        ASSERT (V "input$b" <=? V "input" + V "i" &&? V "input" + V "i" + 1 <=? V "input$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c" >=? 65) (
         ("$a" ::= V "input" + V "i" ;;
          ASSERT (V "input$b" <=? V "input" + V "i" &&? V "input" + V "i" + 1 <=? V "input$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c" <=? 70) ("f" ::= 1))) ;;
      IF (V "f" ==? 1) (
        ("$a" ::= V "input" + V "i" ;;
         ASSERT (V "input$b" <=? V "input" + V "i" &&? V "input" + V "i" + 1 <=? V "input$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        "h" ::= BV.add 32 (V "h") (BV.sub 32 (BV.add 32 10 (V "c")) 65)) (
        ("f" ::= 0 ;;
         ("$a" ::= V "input" + V "i" ;;
          ASSERT (V "input$b" <=? V "input" + V "i" &&? V "input" + V "i" + 1 <=? V "input$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c" >=? 97) (
           ("$a" ::= V "input" + V "i" ;;
            ASSERT (V "input$b" <=? V "input" + V "i" &&? V "input" + V "i" + 1 <=? V "input$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "c" <=? 102) ("f" ::= 1))) ;;
        IF (V "f" ==? 1) (
          ("$a" ::= V "input" + V "i" ;;
           ASSERT (V "input$b" <=? V "input" + V "i" &&? V "input" + V "i" + 1 <=? V "input$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          "h" ::= BV.add 32 (V "h") (BV.sub 32 (BV.add 32 10 (V "c")) 97)) (
          G "ret_read_hex" ::= 0 ;;
          RET))) ;;
    WHEN (V "i" <? 3) ("h" ::= BV.shl 32 (V "h") 4) ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  G "ret_read_hex" ::= V "h" ;;
  RET

def decode_escapeBody : Cmd :=
  "cp" ::= 0 ;;
  "unit1" ::= 0 ;;
  ("seq1" ::= V "src" + 0 ;;
   "seq1$b" ::= V "src$b" ;;
   "seq1$e" ::= V "src$e") ;;
  "nbytes" ::= 0 ;;
  "k_pos" ::= 0 ;;
  "consumed" ::= 0 ;;
  "lead" ::= 0 ;;
  WHEN (V "src_stop" - V "seq1" <? 6) (
    G "ret_decode_escape" ::= 0 ;;
    RET) ;;
  CALL "read_hex" [V "seq1" + 2, V "seq1$b", V "seq1$e"] ;;
  "unit1" ::= G "ret_read_hex" ;;
  WHEN (V "unit1" >=? 56320 &&? V "unit1" <=? 57343) (
    G "ret_decode_escape" ::= 0 ;;
    RET) ;;
  IF (V "unit1" >=? 55296 &&? V "unit1" <=? 56319) (
    ("seq2" ::= V "seq1" + 6 ;;
     "seq2$b" ::= V "seq1$b" ;;
     "seq2$e" ::= V "seq1$e") ;;
    "unit2" ::= 0 ;;
    "consumed" ::= 12 ;;
    WHEN (V "src_stop" - V "seq2" <? 6) (
      G "ret_decode_escape" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "seq2" + 0 ;;
     ASSERT (V "seq2$b" <=? V "seq2" + 0 &&? V "seq2" + 0 + 1 <=? V "seq2$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" !=? 92) (
      G "ret_decode_escape" ::= 0 ;;
      RET) (
      ("$a" ::= V "seq2" + 1 ;;
       ASSERT (V "seq2$b" <=? V "seq2" + 1 &&? V "seq2" + 1 + 1 <=? V "seq2$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" !=? 117) (
        G "ret_decode_escape" ::= 0 ;;
        RET)) ;;
    CALL "read_hex" [V "seq2" + 2, V "seq2$b", V "seq2$e"] ;;
    "unit2" ::= G "ret_read_hex" ;;
    WHEN (V "unit2" <? 56320 ||? V "unit2" >? 57343) (
      G "ret_decode_escape" ::= 0 ;;
      RET) ;;
    "cp" ::= BV.add 32 65536 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "unit1") 1023) 10) (BV.band 32 (V "unit2") 1023))) (
    "consumed" ::= 6 ;;
    "cp" ::= V "unit1") ;;
  IF (V "cp" <? 128) (
    "nbytes" ::= 1) (
    IF (V "cp" <? 2048) (
      "nbytes" ::= 2 ;;
      "lead" ::= 192) (
      IF (V "cp" <? 65536) (
        "nbytes" ::= 3 ;;
        "lead" ::= 224) (
        IF (V "cp" <=? 1114111) (
          "nbytes" ::= 4 ;;
          "lead" ::= 240) (
          G "ret_decode_escape" ::= 0 ;;
          RET)))) ;;
  "k_pos" ::= BV.cast 8 (V "nbytes" - 1) ;;
  WHILE (V "k_pos" >? 0) (
    ("$a" ::= V "dst_slot" + 0 ;;
     ASSERT (V "dst_slot$b" <=? V "dst_slot" + 0 &&? V "dst_slot" + 0 + 8 <=? V "dst_slot$e") ;;
     "o" ::= A "mem" (V "$a") ;;
     "o$b" ::= A "mbase" (V "$a") ;;
     "o$e" ::= A "mend" (V "$a")) ;;
    ("$v" ::= BV.band 64 (BV.bor 64 (V "cp") 128) 191 ;;
     "$a" ::= V "o" + V "k_pos" ;;
     ASSERT (V "o$b" <=? V "o" + V "k_pos" &&? V "o" + V "k_pos" + 1 <=? V "o$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "cp" ::= BV.lshr 64 (V "cp") 6 ;;
    "k_pos" ::= BV.sub 8 (V "k_pos") 1) ;;
  IF (V "nbytes" >? 1) (
    ("$a" ::= V "dst_slot" + 0 ;;
     ASSERT (V "dst_slot$b" <=? V "dst_slot" + 0 &&? V "dst_slot" + 0 + 8 <=? V "dst_slot$e") ;;
     "o" ::= A "mem" (V "$a") ;;
     "o$b" ::= A "mbase" (V "$a") ;;
     "o$e" ::= A "mend" (V "$a")) ;;
    "$v" ::= BV.band 64 (BV.bor 64 (V "cp") (V "lead")) 255 ;;
    "$a" ::= V "o" + 0 ;;
    ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) (
    ("$a" ::= V "dst_slot" + 0 ;;
     ASSERT (V "dst_slot$b" <=? V "dst_slot" + 0 &&? V "dst_slot" + 0 + 8 <=? V "dst_slot$e") ;;
     "o" ::= A "mem" (V "$a") ;;
     "o$b" ::= A "mbase" (V "$a") ;;
     "o$e" ::= A "mend" (V "$a")) ;;
    "$v" ::= BV.band 64 (V "cp") 127 ;;
    "$a" ::= V "o" + 0 ;;
    ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  ("$a" ::= V "dst_slot" + 0 ;;
   ASSERT (V "dst_slot$b" <=? V "dst_slot" + 0 &&? V "dst_slot" + 0 + 8 <=? V "dst_slot$e") ;;
   "o" ::= A "mem" (V "$a") ;;
   "o$b" ::= A "mbase" (V "$a") ;;
   "o$e" ::= A "mend" (V "$a")) ;;
  ("o" ::= V "o" + V "nbytes" ;;
   "o$b" ::= V "o$b" ;;
   "o$e" ::= V "o$e") ;;
  ("$v" ::= V "o" ;;
   "$a" ::= V "dst_slot" + 0 ;;
   ASSERT (V "dst_slot$b" <=? V "dst_slot" + 0 &&? V "dst_slot" + 0 + 8 <=? V "dst_slot$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "o$b" ;;
   "mend"⟦V "$a"⟧ ::= V "o$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  G "ret_decode_escape" ::= V "consumed" ;;
  RET

def read_quotedBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
    "content" ::= A "mem" (V "$a") ;;
    "content$b" ::= A "mbase" (V "$a") ;;
    "content$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "cur" + 16 ;;
    ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
    "off" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("src" ::= V "content" + (V "off" + 1) ;;
    "src$b" ::= V "content$b" ;;
    "src$e" ::= V "content$e") ;;
   ("$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
    "content" ::= A "mem" (V "$a") ;;
    "content$b" ::= A "mbase" (V "$a") ;;
    "content$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "cur" + 16 ;;
    ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
    "off" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("src_stop" ::= V "content" + (V "off" + 1) ;;
    "src_stop$b" ::= V "content$b" ;;
    "src_stop$e" ::= V "content$e") ;;
   CALL "alloca" [8] ;;
   ("ops" ::= G "ret_alloca" + 0 ;;
    "ops$b" ::= G "ret_alloca$b" ;;
    "ops$e" ::= G "ret_alloca$e") ;;
   ("o" ::= 0 ;;
    "o$b" ::= 0 ;;
    "o$e" ::= 0) ;;
   ("$v" ::= V "o" ;;
    "$a" ::= V "ops" + 0 ;;
    ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "o$b" ;;
    "mend"⟦V "$a"⟧ ::= V "o$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("output" ::= 0 ;;
    "output$b" ::= 0 ;;
    "output$e" ::= 0) ;;
   (("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
     "content" ::= A "mem" (V "$a") ;;
     "content$b" ::= A "mbase" (V "$a") ;;
     "content$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "cur" + 16 ;;
     ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
     "off" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "$a" ::= V "content" + V "off" ;;
    ASSERT (V "content$b" <=? V "content" + V "off" &&? V "content" + V "off" + 1 <=? V "content$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "c" !=? 34) (
     WHEN (V "output" !=? 0) (
       ("$a" ::= V "cur" + (32 + 8) ;;
        ASSERT (V "cur$b" <=? V "cur" + (32 + 8) &&? V "cur" + (32 + 8) + 8 <=? V "cur$e") ;;
        "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       CALL "free" [V "output" + 0, V "output$b", V "output$e"] ;;
       "output" ::= 0 ;;
       "output$b" ::= 0 ;;
       "output$e" ::= 0) ;;
     WHEN (V "src" !=? 0) (
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
        "content" ::= A "mem" (V "$a") ;;
        "content$b" ::= A "mbase" (V "$a") ;;
        "content$e" ::= A "mend" (V "$a")) ;;
       "$v" ::= V "src" - V "content" ;;
       "$a" ::= V "cur" + 16 ;;
       ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
     G "ret_read_quoted" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "alloc_len" ::= 0 ;;
   "n_escapes" ::= 0 ;;
   ("go" ::= 0 ;;
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
     "content" ::= A "mem" (V "$a") ;;
     "content$b" ::= A "mbase" (V "$a") ;;
     "content$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "cur" + 8 ;;
     ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
     "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "src_stop" - V "content" <? V "len") (
      ("$a" ::= V "src_stop" + 0 ;;
       ASSERT (V "src_stop$b" <=? V "src_stop" + 0 &&? V "src_stop" + 0 + 1 <=? V "src_stop$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" !=? 34) ("go" ::= 1))) ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "src_stop" + 0 ;;
      ASSERT (V "src_stop$b" <=? V "src_stop" + 0 &&? V "src_stop" + 0 + 1 <=? V "src_stop$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" ==? 92) (
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
        "content" ::= A "mem" (V "$a") ;;
        "content$b" ::= A "mbase" (V "$a") ;;
        "content$e" ::= A "mend" (V "$a")) ;;
       ("$a" ::= V "cur" + 8 ;;
        ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
        "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       WHEN (V "len" <=? V "src_stop" + 1 - V "content") (
         WHEN (V "output" !=? 0) (
           ("$a" ::= V "cur" + (32 + 8) ;;
            ASSERT (V "cur$b" <=? V "cur" + (32 + 8) &&? V "cur" + (32 + 8) + 8 <=? V "cur$e") ;;
            "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           CALL "free" [V "output" + 0, V "output$b", V "output$e"] ;;
           "output" ::= 0 ;;
           "output$b" ::= 0 ;;
           "output$e" ::= 0) ;;
         WHEN (V "src" !=? 0) (
           ("$a" ::= V "cur" + 0 ;;
            ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
            "content" ::= A "mem" (V "$a") ;;
            "content$b" ::= A "mbase" (V "$a") ;;
            "content$e" ::= A "mend" (V "$a")) ;;
           "$v" ::= V "src" - V "content" ;;
           "$a" ::= V "cur" + 16 ;;
           ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
         G "ret_read_quoted" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       "n_escapes" ::= BV.add 64 (V "n_escapes") 1 ;;
       "src_stop" ::= V "src_stop" + 1 ;;
       "src_stop$b" ::= V "src_stop$b" ;;
       "src_stop$e" ::= V "src_stop$e") ;;
     ("src_stop" ::= V "src_stop" + 1 ;;
      "src_stop$b" ::= V "src_stop$b" ;;
      "src_stop$e" ::= V "src_stop$e") ;;
     "go" ::= 0 ;;
     ("$a" ::= V "cur" + 0 ;;
      ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
      "content" ::= A "mem" (V "$a") ;;
      "content$b" ::= A "mbase" (V "$a") ;;
      "content$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "cur" + 8 ;;
      ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
      "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "src_stop" - V "content" <? V "len") (
       ("$a" ::= V "src_stop" + 0 ;;
        ASSERT (V "src_stop$b" <=? V "src_stop" + 0 &&? V "src_stop" + 0 + 1 <=? V "src_stop$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c" !=? 34) ("go" ::= 1))) ;;
   ("$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
    "content" ::= A "mem" (V "$a") ;;
    "content$b" ::= A "mbase" (V "$a") ;;
    "content$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "cur" + 8 ;;
    ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
    "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   IF (V "len" <=? V "src_stop" - V "content") (
     WHEN (V "output" !=? 0) (
       ("$a" ::= V "cur" + (32 + 8) ;;
        ASSERT (V "cur$b" <=? V "cur" + (32 + 8) &&? V "cur" + (32 + 8) + 8 <=? V "cur$e") ;;
        "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       CALL "free" [V "output" + 0, V "output$b", V "output$e"] ;;
       "output" ::= 0 ;;
       "output$b" ::= 0 ;;
       "output$e" ::= 0) ;;
     WHEN (V "src" !=? 0) (
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
        "content" ::= A "mem" (V "$a") ;;
        "content$b" ::= A "mbase" (V "$a") ;;
        "content$e" ::= A "mend" (V "$a")) ;;
       "$v" ::= V "src" - V "content" ;;
       "$a" ::= V "cur" + 16 ;;
       ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
     G "ret_read_quoted" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     ("$a" ::= V "src_stop" + 0 ;;
      ASSERT (V "src_stop$b" <=? V "src_stop" + 0 &&? V "src_stop" + 0 + 1 <=? V "src_stop$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" !=? 34) (
       WHEN (V "output" !=? 0) (
         ("$a" ::= V "cur" + (32 + 8) ;;
          ASSERT (V "cur$b" <=? V "cur" + (32 + 8) &&? V "cur" + (32 + 8) + 8 <=? V "cur$e") ;;
          "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         CALL "free" [V "output" + 0, V "output$b", V "output$e"] ;;
         "output" ::= 0 ;;
         "output$b" ::= 0 ;;
         "output$e" ::= 0) ;;
       WHEN (V "src" !=? 0) (
         ("$a" ::= V "cur" + 0 ;;
          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
          "content" ::= A "mem" (V "$a") ;;
          "content$b" ::= A "mbase" (V "$a") ;;
          "content$e" ::= A "mend" (V "$a")) ;;
         "$v" ::= V "src" - V "content" ;;
         "$a" ::= V "cur" + 16 ;;
         ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
       G "ret_read_quoted" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   ("$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
    "content" ::= A "mem" (V "$a") ;;
    "content$b" ::= A "mbase" (V "$a") ;;
    "content$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "cur" + 16 ;;
    ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
    "off" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   "alloc_len" ::= BV.sub 64 (V "src_stop" - (V "content" + V "off")) (V "n_escapes") ;;
   ("$a" ::= V "cur" + (32 + 0) ;;
    ASSERT (V "cur$b" <=? V "cur" + (32 + 0) &&? V "cur" + (32 + 0) + 8 <=? V "cur$e") ;;
    "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   CALL "malloc" [BV.add 64 (V "alloc_len") 1] ;;
   ("output" ::= G "ret_malloc" + 0 ;;
    "output$b" ::= G "ret_malloc$b" ;;
    "output$e" ::= G "ret_malloc$e") ;;
   WHEN (V "output" ==? 0) (
     WHEN (V "output" !=? 0) (
       ("$a" ::= V "cur" + (32 + 8) ;;
        ASSERT (V "cur$b" <=? V "cur" + (32 + 8) &&? V "cur" + (32 + 8) + 8 <=? V "cur$e") ;;
        "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       CALL "free" [V "output" + 0, V "output$b", V "output$e"] ;;
       "output" ::= 0 ;;
       "output$b" ::= 0 ;;
       "output$e" ::= 0) ;;
     WHEN (V "src" !=? 0) (
       ("$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
        "content" ::= A "mem" (V "$a") ;;
        "content$b" ::= A "mbase" (V "$a") ;;
        "content$e" ::= A "mend" (V "$a")) ;;
       "$v" ::= V "src" - V "content" ;;
       "$a" ::= V "cur" + 16 ;;
       ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
     G "ret_read_quoted" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= V "output" ;;
    "$a" ::= V "ops" + 0 ;;
    ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "output$b" ;;
    "mend"⟦V "$a"⟧ ::= V "output$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   WHILE (V "src" <? V "src_stop") (
     ("$a" ::= V "src" + 0 ;;
      ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "c" !=? 92) (
       ("$a" ::= V "src" + 0 ;;
        ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("src" ::= V "src" + 1 ;;
        "src$b" ::= V "src$b" ;;
        "src$e" ::= V "src$e") ;;
       "c" ::= V "c" ;;
       ("$a" ::= V "ops" + 0 ;;
        ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
        "o" ::= A "mem" (V "$a") ;;
        "o$b" ::= A "mbase" (V "$a") ;;
        "o$e" ::= A "mend" (V "$a")) ;;
       ("o2" ::= V "o" + 1 ;;
        "o2$b" ::= V "o$b" ;;
        "o2$e" ::= V "o$e") ;;
       ("$v" ::= V "o2" ;;
        "$a" ::= V "ops" + 0 ;;
        ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
        "mbase"⟦V "$a"⟧ ::= V "o2$b" ;;
        "mend"⟦V "$a"⟧ ::= V "o2$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP) ;;
       "$v" ::= V "c" ;;
       "$a" ::= V "o" + 0 ;;
       ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) (
       "consumed" ::= 2 ;;
       WHEN (V "src_stop" - V "src" <? 1) (
         WHEN (V "output" !=? 0) (
           ("$a" ::= V "cur" + (32 + 8) ;;
            ASSERT (V "cur$b" <=? V "cur" + (32 + 8) &&? V "cur" + (32 + 8) + 8 <=? V "cur$e") ;;
            "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           CALL "free" [V "output" + 0, V "output$b", V "output$e"] ;;
           "output" ::= 0 ;;
           "output$b" ::= 0 ;;
           "output$e" ::= 0) ;;
         WHEN (V "src" !=? 0) (
           ("$a" ::= V "cur" + 0 ;;
            ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
            "content" ::= A "mem" (V "$a") ;;
            "content$b" ::= A "mbase" (V "$a") ;;
            "content$e" ::= A "mend" (V "$a")) ;;
           "$v" ::= V "src" - V "content" ;;
           "$a" ::= V "cur" + 16 ;;
           ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
         G "ret_read_quoted" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "src" + 1 ;;
        ASSERT (V "src$b" <=? V "src" + 1 &&? V "src" + 1 + 1 <=? V "src$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "c" ==? 98) (
         "c" ::= 8 ;;
         ("$a" ::= V "ops" + 0 ;;
          ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
          "o" ::= A "mem" (V "$a") ;;
          "o$b" ::= A "mbase" (V "$a") ;;
          "o$e" ::= A "mend" (V "$a")) ;;
         ("o2" ::= V "o" + 1 ;;
          "o2$b" ::= V "o$b" ;;
          "o2$e" ::= V "o$e") ;;
         ("$v" ::= V "o2" ;;
          "$a" ::= V "ops" + 0 ;;
          ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "o2$b" ;;
          "mend"⟦V "$a"⟧ ::= V "o2$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         "$v" ::= V "c" ;;
         "$a" ::= V "o" + 0 ;;
         ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) (
         IF (V "c" ==? 102) (
           "c" ::= 12 ;;
           ("$a" ::= V "ops" + 0 ;;
            ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
            "o" ::= A "mem" (V "$a") ;;
            "o$b" ::= A "mbase" (V "$a") ;;
            "o$e" ::= A "mend" (V "$a")) ;;
           ("o2" ::= V "o" + 1 ;;
            "o2$b" ::= V "o$b" ;;
            "o2$e" ::= V "o$e") ;;
           ("$v" ::= V "o2" ;;
            "$a" ::= V "ops" + 0 ;;
            ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
            "mbase"⟦V "$a"⟧ ::= V "o2$b" ;;
            "mend"⟦V "$a"⟧ ::= V "o2$e" ;;
            "mem"⟦V "$a"⟧ ::= V "$v" ;;
            "mem"⟦V "$a" + 1⟧ ::= 0 ;;
            "mem"⟦V "$a" + 2⟧ ::= 0 ;;
            "mem"⟦V "$a" + 3⟧ ::= 0 ;;
            "mem"⟦V "$a" + 4⟧ ::= 0 ;;
            "mem"⟦V "$a" + 5⟧ ::= 0 ;;
            "mem"⟦V "$a" + 6⟧ ::= 0 ;;
            "mem"⟦V "$a" + 7⟧ ::= 0 ;;
            SKIP) ;;
           "$v" ::= V "c" ;;
           "$a" ::= V "o" + 0 ;;
           ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) (
           IF (V "c" ==? 110) (
             "c" ::= 10 ;;
             ("$a" ::= V "ops" + 0 ;;
              ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
              "o" ::= A "mem" (V "$a") ;;
              "o$b" ::= A "mbase" (V "$a") ;;
              "o$e" ::= A "mend" (V "$a")) ;;
             ("o2" ::= V "o" + 1 ;;
              "o2$b" ::= V "o$b" ;;
              "o2$e" ::= V "o$e") ;;
             ("$v" ::= V "o2" ;;
              "$a" ::= V "ops" + 0 ;;
              ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
              "mbase"⟦V "$a"⟧ ::= V "o2$b" ;;
              "mend"⟦V "$a"⟧ ::= V "o2$e" ;;
              "mem"⟦V "$a"⟧ ::= V "$v" ;;
              "mem"⟦V "$a" + 1⟧ ::= 0 ;;
              "mem"⟦V "$a" + 2⟧ ::= 0 ;;
              "mem"⟦V "$a" + 3⟧ ::= 0 ;;
              "mem"⟦V "$a" + 4⟧ ::= 0 ;;
              "mem"⟦V "$a" + 5⟧ ::= 0 ;;
              "mem"⟦V "$a" + 6⟧ ::= 0 ;;
              "mem"⟦V "$a" + 7⟧ ::= 0 ;;
              SKIP) ;;
             "$v" ::= V "c" ;;
             "$a" ::= V "o" + 0 ;;
             ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) (
             IF (V "c" ==? 114) (
               "c" ::= 13 ;;
               ("$a" ::= V "ops" + 0 ;;
                ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
                "o" ::= A "mem" (V "$a") ;;
                "o$b" ::= A "mbase" (V "$a") ;;
                "o$e" ::= A "mend" (V "$a")) ;;
               ("o2" ::= V "o" + 1 ;;
                "o2$b" ::= V "o$b" ;;
                "o2$e" ::= V "o$e") ;;
               ("$v" ::= V "o2" ;;
                "$a" ::= V "ops" + 0 ;;
                ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
                "mbase"⟦V "$a"⟧ ::= V "o2$b" ;;
                "mend"⟦V "$a"⟧ ::= V "o2$e" ;;
                "mem"⟦V "$a"⟧ ::= V "$v" ;;
                "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                SKIP) ;;
               "$v" ::= V "c" ;;
               "$a" ::= V "o" + 0 ;;
               ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) (
               IF (V "c" ==? 116) (
                 "c" ::= 9 ;;
                 ("$a" ::= V "ops" + 0 ;;
                  ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
                  "o" ::= A "mem" (V "$a") ;;
                  "o$b" ::= A "mbase" (V "$a") ;;
                  "o$e" ::= A "mend" (V "$a")) ;;
                 ("o2" ::= V "o" + 1 ;;
                  "o2$b" ::= V "o$b" ;;
                  "o2$e" ::= V "o$e") ;;
                 ("$v" ::= V "o2" ;;
                  "$a" ::= V "ops" + 0 ;;
                  ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
                  "mbase"⟦V "$a"⟧ ::= V "o2$b" ;;
                  "mend"⟦V "$a"⟧ ::= V "o2$e" ;;
                  "mem"⟦V "$a"⟧ ::= V "$v" ;;
                  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                  SKIP) ;;
                 "$v" ::= V "c" ;;
                 "$a" ::= V "o" + 0 ;;
                 ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) (
                 IF (V "c" ==? 34 ||? V "c" ==? 92 ||? V "c" ==? 47) (
                   ("$a" ::= V "src" + 1 ;;
                    ASSERT (V "src$b" <=? V "src" + 1 &&? V "src" + 1 + 1 <=? V "src$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   "c" ::= V "c" ;;
                   ("$a" ::= V "ops" + 0 ;;
                    ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
                    "o" ::= A "mem" (V "$a") ;;
                    "o$b" ::= A "mbase" (V "$a") ;;
                    "o$e" ::= A "mend" (V "$a")) ;;
                   ("o2" ::= V "o" + 1 ;;
                    "o2$b" ::= V "o$b" ;;
                    "o2$e" ::= V "o$e") ;;
                   ("$v" ::= V "o2" ;;
                    "$a" ::= V "ops" + 0 ;;
                    ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
                    "mbase"⟦V "$a"⟧ ::= V "o2$b" ;;
                    "mend"⟦V "$a"⟧ ::= V "o2$e" ;;
                    "mem"⟦V "$a"⟧ ::= V "$v" ;;
                    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                    SKIP) ;;
                   "$v" ::= V "c" ;;
                   "$a" ::= V "o" + 0 ;;
                   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) (
                   IF (V "c" ==? 117) (
                     CALL "decode_escape" [V "src" + 0, V "src$b", V "src$e", V "src_stop" + 0, V "src_stop$b", V "src_stop$e", V "ops" + 0, V "ops$b", V "ops$e"] ;;
                     "consumed" ::= G "ret_decode_escape" ;;
                     WHEN (V "consumed" ==? 0) (
                       WHEN (V "output" !=? 0) (
                         ("$a" ::= V "cur" + (32 + 8) ;;
                          ASSERT (V "cur$b" <=? V "cur" + (32 + 8) &&? V "cur" + (32 + 8) + 8 <=? V "cur$e") ;;
                          "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                         CALL "free" [V "output" + 0, V "output$b", V "output$e"] ;;
                         "output" ::= 0 ;;
                         "output$b" ::= 0 ;;
                         "output$e" ::= 0) ;;
                       WHEN (V "src" !=? 0) (
                         ("$a" ::= V "cur" + 0 ;;
                          ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
                          "content" ::= A "mem" (V "$a") ;;
                          "content$b" ::= A "mbase" (V "$a") ;;
                          "content$e" ::= A "mend" (V "$a")) ;;
                         "$v" ::= V "src" - V "content" ;;
                         "$a" ::= V "cur" + 16 ;;
                         ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
                         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                         SKIP) ;;
                       G "ret_read_quoted" ::= 0 ;;
                       G "stk_top" ::= V "$sp" ;;
                       RET)) (
                     WHEN (V "output" !=? 0) (
                       ("$a" ::= V "cur" + (32 + 8) ;;
                        ASSERT (V "cur$b" <=? V "cur" + (32 + 8) &&? V "cur" + (32 + 8) + 8 <=? V "cur$e") ;;
                        "fp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                       CALL "free" [V "output" + 0, V "output$b", V "output$e"] ;;
                       "output" ::= 0 ;;
                       "output$b" ::= 0 ;;
                       "output$e" ::= 0) ;;
                     WHEN (V "src" !=? 0) (
                       ("$a" ::= V "cur" + 0 ;;
                        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
                        "content" ::= A "mem" (V "$a") ;;
                        "content$b" ::= A "mbase" (V "$a") ;;
                        "content$e" ::= A "mend" (V "$a")) ;;
                       "$v" ::= V "src" - V "content" ;;
                       "$a" ::= V "cur" + 16 ;;
                       ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                       SKIP) ;;
                     G "ret_read_quoted" ::= 0 ;;
                     G "stk_top" ::= V "$sp" ;;
                     RET))))))) ;;
       "src" ::= V "src" + V "consumed" ;;
       "src$b" ::= V "src$b" ;;
       "src$e" ::= V "src$e")) ;;
   ("$a" ::= V "ops" + 0 ;;
    ASSERT (V "ops$b" <=? V "ops" + 0 &&? V "ops" + 0 + 8 <=? V "ops$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "o" + 0 ;;
    ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 16 ;;
    "$a" ::= V "item" + 24 ;;
    ASSERT (V "item$b" <=? V "item" + 24 &&? V "item" + 24 + 4 <=? V "item$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= V "output" ;;
    "$a" ::= V "item" + 32 ;;
    ASSERT (V "item$b" <=? V "item" + 32 &&? V "item" + 32 + 8 <=? V "item$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "output$b" ;;
    "mend"⟦V "$a"⟧ ::= V "output$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
    "content" ::= A "mem" (V "$a") ;;
    "content$b" ::= A "mbase" (V "$a") ;;
    "content$e" ::= A "mend" (V "$a")) ;;
   ("$v" ::= V "src_stop" - V "content" ;;
    "$a" ::= V "cur" + 16 ;;
    ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$a" ::= V "cur" + 16 ;;
    ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
    "off" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$v" ::= BV.add 64 (V "off") 1 ;;
    "$a" ::= V "cur" + 16 ;;
    ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 8 <=? V "cur$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_read_quoted" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- The quoted-text reader of the library code on the whole input: a cursor
on the stack over the input at offset 0, a fresh node, and the check that
the cursor has a byte before the call (`read_quoted` reads it unchecked). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_read_hex" : GVar), ("ret_decode_escape" : GVar), ("ret_read_quoted" : GVar), ("ret_fresh_node" : GVar), ("ret_fresh_node$b" : GVar), ("ret_fresh_node$e" : GVar), ("g_alloc" : GVar), ("g_alloc$b" : GVar), ("g_alloc$e" : GVar), ("h_buffer" : GVar), ("h_buffer$b" : GVar), ("h_buffer$e" : GVar), ("h_item" : GVar), ("h_item$b" : GVar), ("h_item$e" : GVar), ("h_state" : GVar)]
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
    (("main", proc [] ["t", "t$b", "t$e", "off", "len", "hk", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("fresh_node", proc ["hooks", "hooks$b", "hooks$e"] ["node", "node$b", "node$e", "fp", "$a", "$v"] fresh_nodeBody) : PName × Proc),
    (("read_hex", proc ["input", "input$b", "input$e"] ["h", "i", "c", "f", "$a", "$v"] read_hexBody) : PName × Proc),
    (("decode_escape", proc ["src", "src$b", "src$e", "src_stop", "src_stop$b", "src_stop$e", "dst_slot", "dst_slot$b", "dst_slot$e"] [("seq1" : Var), ("seq1$b" : Var), ("seq1$e" : Var), ("seq2" : Var), ("seq2$b" : Var), ("seq2$e" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("cp" : Var), ("unit1" : Var), ("unit2" : Var), ("nbytes" : Var), ("k_pos" : Var), ("consumed" : Var), ("lead" : Var), ("c" : Var), ("$a" : Var), ("$v" : Var)] decode_escapeBody) : PName × Proc),
    (("read_quoted", proc ["item", "item$b", "item$e", "cur", "cur$b", "cur$e"] [("src" : Var), ("src$b" : Var), ("src$e" : Var), ("src_stop" : Var), ("src_stop$b" : Var), ("src_stop$e" : Var), ("output" : Var), ("output$b" : Var), ("output$e" : Var), ("content" : Var), ("content$b" : Var), ("content$e" : Var), ("ops" : Var), ("ops$b" : Var), ("ops$e" : Var), ("o" : Var), ("o$b" : Var), ("o$e" : Var), ("o2" : Var), ("o2$b" : Var), ("o2$e" : Var), ("alloc_len" : Var), ("n_escapes" : Var), ("consumed" : Var), ("off" : Var), ("len" : Var), ("c" : Var), ("go" : Var), ("fp" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] read_quotedBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T012
