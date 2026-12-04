/-
  memsafe benchmark `memsafe_367`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T367Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T367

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
  (CALL "galloc" [11] ;;
   (G "g_dec" ::= G "ret_galloc" + 0 ;;
    G "g_dec$b" ::= G "ret_galloc$b" ;;
    G "g_dec$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_dec" + 0 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 0 &&? G "g_dec" + 0 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_dec" + 1 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 1 &&? G "g_dec" + 1 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 50 ;;
    "$a" ::= G "g_dec" + 2 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 2 &&? G "g_dec" + 2 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 51 ;;
    "$a" ::= G "g_dec" + 3 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 3 &&? G "g_dec" + 3 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 52 ;;
    "$a" ::= G "g_dec" + 4 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 4 &&? G "g_dec" + 4 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 53 ;;
    "$a" ::= G "g_dec" + 5 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 5 &&? G "g_dec" + 5 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 54 ;;
    "$a" ::= G "g_dec" + 6 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 6 &&? G "g_dec" + 6 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 55 ;;
    "$a" ::= G "g_dec" + 7 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 7 &&? G "g_dec" + 7 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 56 ;;
    "$a" ::= G "g_dec" + 8 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 8 &&? G "g_dec" + 8 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 57 ;;
    "$a" ::= G "g_dec" + 9 ;;
    ASSERT (G "g_dec$b" <=? G "g_dec" + 9 &&? G "g_dec" + 9 + 1 <=? G "g_dec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  ((CALL "galloc" [17] ;;
    (G "g_hex_lc" ::= G "ret_galloc" + 0 ;;
     G "g_hex_lc$b" ::= G "ret_galloc$b" ;;
     G "g_hex_lc$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 48 ;;
     "$a" ::= G "g_hex_lc" + 0 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 0 &&? G "g_hex_lc" + 0 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 49 ;;
     "$a" ::= G "g_hex_lc" + 1 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 1 &&? G "g_hex_lc" + 1 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 50 ;;
     "$a" ::= G "g_hex_lc" + 2 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 2 &&? G "g_hex_lc" + 2 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 51 ;;
     "$a" ::= G "g_hex_lc" + 3 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 3 &&? G "g_hex_lc" + 3 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 52 ;;
     "$a" ::= G "g_hex_lc" + 4 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 4 &&? G "g_hex_lc" + 4 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 53 ;;
     "$a" ::= G "g_hex_lc" + 5 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 5 &&? G "g_hex_lc" + 5 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 54 ;;
     "$a" ::= G "g_hex_lc" + 6 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 6 &&? G "g_hex_lc" + 6 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 55 ;;
     "$a" ::= G "g_hex_lc" + 7 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 7 &&? G "g_hex_lc" + 7 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 56 ;;
     "$a" ::= G "g_hex_lc" + 8 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 8 &&? G "g_hex_lc" + 8 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 57 ;;
     "$a" ::= G "g_hex_lc" + 9 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 9 &&? G "g_hex_lc" + 9 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 97 ;;
     "$a" ::= G "g_hex_lc" + 10 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 10 &&? G "g_hex_lc" + 10 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 98 ;;
     "$a" ::= G "g_hex_lc" + 11 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 11 &&? G "g_hex_lc" + 11 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 99 ;;
     "$a" ::= G "g_hex_lc" + 12 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 12 &&? G "g_hex_lc" + 12 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 100 ;;
     "$a" ::= G "g_hex_lc" + 13 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 13 &&? G "g_hex_lc" + 13 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 101 ;;
     "$a" ::= G "g_hex_lc" + 14 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 14 &&? G "g_hex_lc" + 14 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 102 ;;
     "$a" ::= G "g_hex_lc" + 15 ;;
     ASSERT (G "g_hex_lc$b" <=? G "g_hex_lc" + 15 &&? G "g_hex_lc" + 15 + 1 <=? G "g_hex_lc$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [17] ;;
   (G "g_hex_uc" ::= G "ret_galloc" + 0 ;;
    G "g_hex_uc$b" ::= G "ret_galloc$b" ;;
    G "g_hex_uc$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_hex_uc" + 0 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 0 &&? G "g_hex_uc" + 0 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_hex_uc" + 1 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 1 &&? G "g_hex_uc" + 1 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 50 ;;
    "$a" ::= G "g_hex_uc" + 2 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 2 &&? G "g_hex_uc" + 2 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 51 ;;
    "$a" ::= G "g_hex_uc" + 3 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 3 &&? G "g_hex_uc" + 3 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 52 ;;
    "$a" ::= G "g_hex_uc" + 4 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 4 &&? G "g_hex_uc" + 4 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 53 ;;
    "$a" ::= G "g_hex_uc" + 5 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 5 &&? G "g_hex_uc" + 5 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 54 ;;
    "$a" ::= G "g_hex_uc" + 6 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 6 &&? G "g_hex_uc" + 6 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 55 ;;
    "$a" ::= G "g_hex_uc" + 7 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 7 &&? G "g_hex_uc" + 7 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 56 ;;
    "$a" ::= G "g_hex_uc" + 8 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 8 &&? G "g_hex_uc" + 8 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 57 ;;
    "$a" ::= G "g_hex_uc" + 9 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 9 &&? G "g_hex_uc" + 9 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 65 ;;
    "$a" ::= G "g_hex_uc" + 10 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 10 &&? G "g_hex_uc" + 10 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 66 ;;
    "$a" ::= G "g_hex_uc" + 11 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 11 &&? G "g_hex_uc" + 11 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 67 ;;
    "$a" ::= G "g_hex_uc" + 12 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 12 &&? G "g_hex_uc" + 12 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 68 ;;
    "$a" ::= G "g_hex_uc" + 13 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 13 &&? G "g_hex_uc" + 13 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 69 ;;
    "$a" ::= G "g_hex_uc" + 14 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 14 &&? G "g_hex_uc" + 14 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 70 ;;
    "$a" ::= G "g_hex_uc" + 15 ;;
    ASSERT (G "g_hex_uc$b" <=? G "g_hex_uc" + 15 &&? G "g_hex_uc" + 15 + 1 <=? G "g_hex_uc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" ==? 0) (
    G "h_state" ::= 2) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_kind" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "malloc" [BV.add 64 (BV.sub 64 (G "$n") 1) 1] ;;
    (G "h_src" ::= G "ret_malloc" + 0 ;;
     G "h_src$b" ::= G "ret_malloc$b" ;;
     G "h_src$e" ::= G "ret_malloc$e") ;;
    IF (G "h_src" ==? 0) (
      G "h_state" ::= 0) (
      (G "h_from" ::= G "$in" + 1 ;;
       G "h_from$b" ::= G "$in$b" ;;
       G "h_from$e" ::= G "$in$e") ;;
      CALL "memcpy" [G "h_src" + 0, G "h_src$b", G "h_src$e", G "h_from" + 0, G "h_from$b", G "h_from$e", BV.sub 64 (G "$n") 1] ;;
      ("$v" ::= 0 ;;
       "$a" ::= G "h_src" + BV.sub 64 (G "$n") 1 ;;
       ASSERT (G "h_src$b" <=? G "h_src" + BV.sub 64 (G "$n") 1 &&? G "h_src" + BV.sub 64 (G "$n") 1 + 1 <=? G "h_src$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      IF (G "h_kind" ==? 2) (G "h_room" ::= 4) (G "h_room" ::= 16) ;;
      CALL "malloc" [G "h_room"] ;;
      (G "h_dst" ::= G "ret_malloc" + 0 ;;
       G "h_dst$b" ::= G "ret_malloc$b" ;;
       G "h_dst$e" ::= G "ret_malloc$e") ;;
      IF (G "h_dst" ==? 0) (
        G "h_state" ::= 0) (
        CALL "memset" [G "h_dst" + 0, G "h_dst$b", G "h_dst$e", 170, G "h_room"] ;;
        G "h_state" ::= 1 ;;
        CALL "scan_text" [G "h_kind", G "h_src" + 0, G "h_src$b", G "h_src$e", G "h_dst" + 0, G "h_dst$b", G "h_dst$e"])))

def find_charBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  (G "ret_find_char" ::= 0 ;;
   G "ret_find_char$b" ::= 0 ;;
   G "ret_find_char$e" ::= 0) ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? BV.cast 8 (V "c")) (
      (G "ret_find_char" ::= V "s" + V "i" ;;
       G "ret_find_char$b" ::= V "s$b" ;;
       G "ret_find_char$e" ::= V "s$e") ;;
      "go" ::= 0) (
      IF (V "x" ==? 0) ("go" ::= 0) ("i" ::= BV.add 64 (V "i") 1)))

def scan_quadBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("in_num" ::= 0 ;;
   "parts" ::= 0 ;;
   CALL "alloca" [4] ;;
   ("tmp" ::= G "ret_alloca" + 0 ;;
    "tmp$b" ::= G "ret_alloca$b" ;;
    "tmp$e" ::= G "ret_alloca$e") ;;
   ("wp" ::= V "tmp" + 0 ;;
    "wp$b" ::= V "tmp$b" ;;
    "wp$e" ::= V "tmp$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "wp" + 0 ;;
    ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 1 <=? V "wp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   (("$a" ::= V "src" + 0 ;;
     ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
   ("src" ::= V "src" + 1 ;;
    "src$b" ::= V "src$b" ;;
    "src$e" ::= V "src$e") ;;
   WHILE (V "c" !=? 0) (
     CALL "find_char" [G "g_dec" + 0, G "g_dec$b", G "g_dec$e", V "c"] ;;
     ("hit" ::= G "ret_find_char" + 0 ;;
      "hit$b" ::= G "ret_find_char$b" ;;
      "hit$e" ::= G "ret_find_char$e") ;;
     IF (V "hit" !=? 0) (
       ("$a" ::= V "wp" + 0 ;;
        ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 1 <=? V "wp$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * 0) ;;
       "next_v" ::= BV.cast 32 (V "t" * 10 + (V "hit" - G "g_dec")) ;;
       WHEN (V "in_num" !=? 0) (
         ("$a" ::= V "wp" + 0 ;;
          ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 1 <=? V "wp$e") ;;
          "t" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "t" ==? 0) (
           G "ret_scan_quad" ::= -22 ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) ;;
       WHEN (V "next_v" >? 255) (
         G "ret_scan_quad" ::= -22 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$v" ::= V "next_v" ;;
        "$a" ::= V "wp" + 0 ;;
        ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 1 <=? V "wp$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       WHEN (V "in_num" ==? 0) (
         "parts" ::= V "parts" + 1 ;;
         WHEN (V "parts" >? 4) (
           G "ret_scan_quad" ::= -22 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         "in_num" ::= 1)) (
       IF (V "c" ==? 46 &&? V "in_num" !=? 0) (
         WHEN (V "parts" ==? 4) (
           G "ret_scan_quad" ::= -22 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         ("wp" ::= V "wp" + 1 ;;
          "wp$b" ::= V "wp$b" ;;
          "wp$e" ::= V "wp$e") ;;
         ("$v" ::= 0 ;;
          "$a" ::= V "wp" + 0 ;;
          ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 1 <=? V "wp$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "in_num" ::= 0) (
         G "ret_scan_quad" ::= -22 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     (("$a" ::= V "src" + 0 ;;
       ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     "src" ::= V "src" + 1 ;;
     "src$b" ::= V "src$b" ;;
     "src$e" ::= V "src$e") ;;
   WHEN (V "parts" <? 4) (
     G "ret_scan_quad" ::= -22 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "memcpy" [V "dst" + 0, V "dst$b", V "dst$e", V "tmp" + 0, V "tmp$b", V "tmp$e", 4] ;;
   G "ret_scan_quad" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def scan_groupsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [16] ;;
   ("tmp" ::= G "ret_alloca" + 0 ;;
    "tmp$b" ::= G "ret_alloca$b" ;;
    "tmp$e" ::= G "ret_alloca$e") ;;
   ("wp" ::= V "tmp" + 0 ;;
    "wp$b" ::= V "tmp$b" ;;
    "wp$e" ::= V "tmp$e") ;;
   CALL "memset" [V "wp" + 0, V "wp$b", V "wp$e", 0, 16] ;;
   ("stop_at" ::= V "wp" + 16 ;;
    "stop_at$b" ::= V "wp$b" ;;
    "stop_at$e" ::= V "wp$e") ;;
   ("gap" ::= 0 ;;
    "gap$b" ::= 0 ;;
    "gap$e" ::= 0) ;;
   (("$a" ::= V "src" + 0 ;;
     ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
   WHEN (V "c" ==? 58) (
     ("src" ::= V "src" + 1 ;;
      "src$b" ::= V "src$b" ;;
      "src$e" ::= V "src$e") ;;
     (("$a" ::= V "src" + 0 ;;
       ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     WHEN (V "c" !=? 58) (
       G "ret_scan_groups" ::= -22 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   ("tok" ::= V "src" + 0 ;;
    "tok$b" ::= V "src$b" ;;
    "tok$e" ::= V "src$e") ;;
   "ndig" ::= 0 ;;
   "acc" ::= 0 ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     (("$a" ::= V "src" + 0 ;;
       ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("src" ::= V "src" + 1 ;;
      "src$b" ::= V "src$b" ;;
      "src$e" ::= V "src$e") ;;
     IF (V "c" ==? 0) (
       "go" ::= 0) (
       ("tbl" ::= G "g_hex_lc" + 0 ;;
        "tbl$b" ::= G "g_hex_lc$b" ;;
        "tbl$e" ::= G "g_hex_lc$e") ;;
       CALL "find_char" [V "tbl" + 0, V "tbl$b", V "tbl$e", V "c"] ;;
       ("hit" ::= G "ret_find_char" + 0 ;;
        "hit$b" ::= G "ret_find_char$b" ;;
        "hit$e" ::= G "ret_find_char$e") ;;
       WHEN (V "hit" ==? 0) (
         ("tbl" ::= G "g_hex_uc" + 0 ;;
          "tbl$b" ::= G "g_hex_uc$b" ;;
          "tbl$e" ::= G "g_hex_uc$e") ;;
         CALL "find_char" [V "tbl" + 0, V "tbl$b", V "tbl$e", V "c"] ;;
         "hit" ::= G "ret_find_char" + 0 ;;
         "hit$b" ::= G "ret_find_char$b" ;;
         "hit$e" ::= G "ret_find_char$e") ;;
       IF (V "hit" !=? 0) (
         "acc" ::= BV.shl 32 (V "acc") 4 ;;
         "acc" ::= BV.cast 32 (BV.bor 64 (V "acc") (V "hit" - V "tbl")) ;;
         "ndig" ::= V "ndig" + 1 ;;
         WHEN (V "ndig" >? 4) (
           G "ret_scan_groups" ::= -22 ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) (
         IF (V "c" ==? 58) (
           ("tok" ::= V "src" + 0 ;;
            "tok$b" ::= V "src$b" ;;
            "tok$e" ::= V "src$e") ;;
           IF (V "ndig" ==? 0) (
             WHEN (V "gap" !=? 0) (
               G "ret_scan_groups" ::= -22 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) ;;
             "gap" ::= V "wp" + 0 ;;
             "gap$b" ::= V "wp$b" ;;
             "gap$e" ::= V "wp$e") (
             (("$a" ::= V "src" + 0 ;;
               ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
               "x" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
             WHEN (V "x" ==? 0) (
               G "ret_scan_groups" ::= -22 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) ;;
             WHEN (V "stop_at" <? V "wp" + 2) (
               G "ret_scan_groups" ::= -22 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) ;;
             ("$v" ::= BV.band 32 (BV.lshr 32 (V "acc") 8) 255 ;;
              "$a" ::= V "wp" + 0 ;;
              ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 1 <=? V "wp$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             ("wp" ::= V "wp" + 1 ;;
              "wp$b" ::= V "wp$b" ;;
              "wp$e" ::= V "wp$e") ;;
             ("$v" ::= BV.band 32 (V "acc") 255 ;;
              "$a" ::= V "wp" + 0 ;;
              ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 1 <=? V "wp$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             ("wp" ::= V "wp" + 1 ;;
              "wp$b" ::= V "wp$b" ;;
              "wp$e" ::= V "wp$e") ;;
             "ndig" ::= 0 ;;
             "acc" ::= 0)) (
           IF (V "c" ==? 46 &&? V "wp" + 4 <=? V "stop_at") (
             CALL "scan_quad" [V "tok" + 0, V "tok$b", V "tok$e", V "wp" + 0, V "wp$b", V "wp$e"] ;;
             "err" ::= G "ret_scan_quad" ;;
             IF (V "err" ==? 0) (
               ("wp" ::= V "wp" + 4 ;;
                "wp$b" ::= V "wp$b" ;;
                "wp$e" ::= V "wp$e") ;;
               "ndig" ::= 0 ;;
               "go" ::= 0) (
               G "ret_scan_groups" ::= -22 ;;
               G "stk_top" ::= V "$sp" ;;
               RET)) (
             G "ret_scan_groups" ::= -22 ;;
             G "stk_top" ::= V "$sp" ;;
             RET))))) ;;
   WHEN (V "ndig" !=? 0) (
     WHEN (V "stop_at" <? V "wp" + 2) (
       G "ret_scan_groups" ::= -22 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$v" ::= BV.band 32 (BV.lshr 32 (V "acc") 8) 255 ;;
      "$a" ::= V "wp" + 0 ;;
      ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 1 <=? V "wp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("wp" ::= V "wp" + 1 ;;
      "wp$b" ::= V "wp$b" ;;
      "wp$e" ::= V "wp$e") ;;
     ("$v" ::= BV.band 32 (V "acc") 255 ;;
      "$a" ::= V "wp" + 0 ;;
      ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 1 <=? V "wp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "wp" ::= V "wp" + 1 ;;
     "wp$b" ::= V "wp$b" ;;
     "wp$e" ::= V "wp$e") ;;
   WHEN (V "gap" !=? 0) (
     "n" ::= BV.cast 32 (V "wp" - V "gap") ;;
     WHEN (V "n" >=? 2147483648) ("n" ::= V "n" - 4294967296) ;;
     WHEN (V "wp" ==? V "stop_at") (
       G "ret_scan_groups" ::= -22 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "i" ::= 1 ;;
     WHILE (V "i" <=? V "n") (
       ("$a" ::= V "gap" + (V "n" - V "i") ;;
        ASSERT (V "gap$b" <=? V "gap" + (V "n" - V "i") &&? V "gap" + (V "n" - V "i") + 1 <=? V "gap$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$v" ::= V "x" ;;
        "$a" ::= V "stop_at" + -V "i" ;;
        ASSERT (V "stop_at$b" <=? V "stop_at" + -V "i" &&? V "stop_at" + -V "i" + 1 <=? V "stop_at$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 0 ;;
        "$a" ::= V "gap" + (V "n" - V "i") ;;
        ASSERT (V "gap$b" <=? V "gap" + (V "n" - V "i") &&? V "gap" + (V "n" - V "i") + 1 <=? V "gap$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "i" ::= V "i" + 1) ;;
     "wp" ::= V "stop_at" + 0 ;;
     "wp$b" ::= V "stop_at$b" ;;
     "wp$e" ::= V "stop_at$e") ;;
   WHEN (V "wp" !=? V "stop_at") (
     G "ret_scan_groups" ::= -22 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "memcpy" [V "dst" + 0, V "dst$b", V "dst$e", V "tmp" + 0, V "tmp$b", V "tmp$e", 16] ;;
   G "ret_scan_groups" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def scan_textBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (WHEN (V "src" ==? 0 ||? V "dst" ==? 0) (
     G "ret_scan_text" ::= -22 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   IF (V "kind" ==? 2) (
     CALL "scan_quad" [V "src" + 0, V "src$b", V "src$e", V "dst" + 0, V "dst$b", V "dst$e"] ;;
     G "ret_scan_text" ::= G "ret_scan_quad" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     IF (V "kind" ==? 10) (
       CALL "find_char" [V "src" + 0, V "src$b", V "src$e", 37] ;;
       ("pct" ::= G "ret_find_char" + 0 ;;
        "pct$b" ::= G "ret_find_char$b" ;;
        "pct$e" ::= G "ret_find_char$e") ;;
       IF (V "pct" !=? 0) (
         CALL "alloca" [46] ;;
         ("cut" ::= G "ret_alloca" + 0 ;;
          "cut$b" ::= G "ret_alloca$b" ;;
          "cut$e" ::= G "ret_alloca$e") ;;
         "len" ::= BV.cast 32 (V "pct" - V "src") ;;
         WHEN (V "len" >=? 2147483648) ("len" ::= V "len" - 4294967296) ;;
         WHEN (V "len" >? 45) (
           G "ret_scan_text" ::= -22 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         CALL "memcpy" [V "cut" + 0, V "cut$b", V "cut$e", V "src" + 0, V "src$b", V "src$e", BV.cast 64 (V "len")] ;;
         ("$v" ::= 0 ;;
          "$a" ::= V "cut" + V "len" ;;
          ASSERT (V "cut$b" <=? V "cut" + V "len" &&? V "cut" + V "len" + 1 <=? V "cut$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         CALL "scan_groups" [V "cut" + 0, V "cut$b", V "cut$e", V "dst" + 0, V "dst$b", V "dst$e"] ;;
         G "ret_scan_text" ::= G "ret_scan_groups" ;;
         G "stk_top" ::= V "$sp" ;;
         RET) (
         CALL "scan_groups" [V "src" + 0, V "src$b", V "src$e", V "dst" + 0, V "dst$b", V "dst$e"] ;;
         G "ret_scan_text" ::= G "ret_scan_groups" ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) (
       G "ret_scan_text" ::= -97 ;;
       G "stk_top" ::= V "$sp" ;;
       RET))) ;;
  G "stk_top" ::= V "$sp"

/-- A front end selecting one of two text readers by a kind selector: four
decimal parts (`scanQuad`) or 16-bit hexadecimal groups
(`scanGroups`), the latter after cutting the text at its
first `%`, by copying the part before it into a 46-byte stack string. The
harness takes the selector from the first input byte and the text from the
rest. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_scan_text" : GVar), ("ret_scan_quad" : GVar), ("h_state" : GVar), ("h_kind" : GVar), ("h_room" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("g_dec" : GVar), ("g_dec$b" : GVar), ("g_dec$e" : GVar), ("h_src" : GVar), ("h_src$b" : GVar), ("h_src$e" : GVar), ("h_from" : GVar), ("h_from$b" : GVar), ("h_from$e" : GVar), ("h_dst" : GVar), ("h_dst$b" : GVar), ("h_dst$e" : GVar), ("g_hex_lc" : GVar), ("g_hex_lc$b" : GVar), ("g_hex_lc$e" : GVar), ("g_hex_uc" : GVar), ("g_hex_uc$b" : GVar), ("g_hex_uc$e" : GVar), ("ret_scan_groups" : GVar)]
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
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["i", "x", "go", "$a", "$v"] find_charBody) : PName × Proc),
    (("scan_quad", proc ["src", "src$b", "src$e", "dst", "dst$b", "dst$e"] [("in_num" : Var), ("parts" : Var), ("c" : Var), ("t" : Var), ("next_v" : Var), ("go" : Var), ("tmp" : Var), ("tmp$b" : Var), ("tmp$e" : Var), ("wp" : Var), ("wp$b" : Var), ("wp$e" : Var), ("hit" : Var), ("hit$b" : Var), ("hit$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] scan_quadBody) : PName × Proc),
    (("scan_groups", proc ["src", "src$b", "src$e", "dst", "dst$b", "dst$e"] [("c" : Var), ("x" : Var), ("ndig" : Var), ("acc" : Var), ("n" : Var), ("i" : Var), ("err" : Var), ("go" : Var), ("tmp" : Var), ("tmp$b" : Var), ("tmp$e" : Var), ("wp" : Var), ("wp$b" : Var), ("wp$e" : Var), ("stop_at" : Var), ("stop_at$b" : Var), ("stop_at$e" : Var), ("gap" : Var), ("gap$b" : Var), ("gap$e" : Var), ("tok" : Var), ("tok$b" : Var), ("tok$e" : Var), ("tbl" : Var), ("tbl$b" : Var), ("tbl$e" : Var), ("hit" : Var), ("hit$b" : Var), ("hit$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] scan_groupsBody) : PName × Proc),
    (("scan_text", proc ["kind", "src", "src$b", "src$e", "dst", "dst$b", "dst$e"] ["len", "pct", "pct$b", "pct$e", "cut", "cut$b", "cut$e", "$a", "$v", "$sp"] scan_textBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T367
