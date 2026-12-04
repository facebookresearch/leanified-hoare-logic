/-
  memsafe benchmark `memsafe_512`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T512Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND blessing
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T512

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
   (CALL "galloc" [256] ;;
    (G "g_class" ::= G "ret_galloc" + 0 ;;
     G "g_class$b" ::= G "ret_galloc$b" ;;
     G "g_class$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_class" + 9 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 9 &&? G "g_class" + 9 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_class" + 10 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 10 &&? G "g_class" + 10 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_class" + 11 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 11 &&? G "g_class" + 11 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_class" + 12 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 12 &&? G "g_class" + 12 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_class" + 13 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 13 &&? G "g_class" + 13 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "g_class" + 32 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 32 &&? G "g_class" + 32 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 128 ;;
     "$a" ::= G "g_class" + 34 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 34 &&? G "g_class" + 34 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 36 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 36 &&? G "g_class" + 36 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 128 ;;
     "$a" ::= G "g_class" + 39 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 39 &&? G "g_class" + 39 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 48 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 48 &&? G "g_class" + 48 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 49 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 49 &&? G "g_class" + 49 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 50 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 50 &&? G "g_class" + 50 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 51 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 51 &&? G "g_class" + 51 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 52 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 52 &&? G "g_class" + 52 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 53 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 53 &&? G "g_class" + 53 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 54 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 54 &&? G "g_class" + 54 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 55 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 55 &&? G "g_class" + 55 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 56 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 56 &&? G "g_class" + 56 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 12 ;;
     "$a" ::= G "g_class" + 57 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 57 &&? G "g_class" + 57 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_class" + 65 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 65 &&? G "g_class" + 65 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_class" + 66 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 66 &&? G "g_class" + 66 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_class" + 67 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 67 &&? G "g_class" + 67 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_class" + 68 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 68 &&? G "g_class" + 68 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_class" + 69 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 69 &&? G "g_class" + 69 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 10 ;;
     "$a" ::= G "g_class" + 70 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 70 &&? G "g_class" + 70 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 71 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 71 &&? G "g_class" + 71 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 72 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 72 &&? G "g_class" + 72 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 73 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 73 &&? G "g_class" + 73 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 74 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 74 &&? G "g_class" + 74 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 75 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 75 &&? G "g_class" + 75 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 76 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 76 &&? G "g_class" + 76 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 77 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 77 &&? G "g_class" + 77 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 78 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 78 &&? G "g_class" + 78 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 79 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 79 &&? G "g_class" + 79 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 80 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 80 &&? G "g_class" + 80 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 81 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 81 &&? G "g_class" + 81 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 82 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 82 &&? G "g_class" + 82 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 83 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 83 &&? G "g_class" + 83 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 84 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 84 &&? G "g_class" + 84 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 85 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 85 &&? G "g_class" + 85 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 86 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 86 &&? G "g_class" + 86 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 87 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 87 &&? G "g_class" + 87 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 88 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 88 &&? G "g_class" + 88 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 89 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 89 &&? G "g_class" + 89 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 2 ;;
     "$a" ::= G "g_class" + 90 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 90 &&? G "g_class" + 90 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 128 ;;
     "$a" ::= G "g_class" + 91 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 91 &&? G "g_class" + 91 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 95 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 95 &&? G "g_class" + 95 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 128 ;;
     "$a" ::= G "g_class" + 96 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 96 &&? G "g_class" + 96 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_class" + 97 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 97 &&? G "g_class" + 97 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_class" + 98 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 98 &&? G "g_class" + 98 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_class" + 99 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 99 &&? G "g_class" + 99 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_class" + 100 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 100 &&? G "g_class" + 100 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_class" + 101 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 101 &&? G "g_class" + 101 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_class" + 102 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 102 &&? G "g_class" + 102 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 103 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 103 &&? G "g_class" + 103 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 104 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 104 &&? G "g_class" + 104 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 105 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 105 &&? G "g_class" + 105 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 106 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 106 &&? G "g_class" + 106 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 107 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 107 &&? G "g_class" + 107 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 108 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 108 &&? G "g_class" + 108 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 109 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 109 &&? G "g_class" + 109 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 110 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 110 &&? G "g_class" + 110 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 111 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 111 &&? G "g_class" + 111 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 112 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 112 &&? G "g_class" + 112 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 113 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 113 &&? G "g_class" + 113 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 114 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 114 &&? G "g_class" + 114 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 115 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 115 &&? G "g_class" + 115 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 116 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 116 &&? G "g_class" + 116 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 117 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 117 &&? G "g_class" + 117 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 118 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 118 &&? G "g_class" + 118 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 119 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 119 &&? G "g_class" + 119 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 120 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 120 &&? G "g_class" + 120 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 121 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 121 &&? G "g_class" + 121 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 34 ;;
     "$a" ::= G "g_class" + 122 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 122 &&? G "g_class" + 122 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 128 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 128 &&? G "g_class" + 128 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 129 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 129 &&? G "g_class" + 129 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 130 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 130 &&? G "g_class" + 130 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 131 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 131 &&? G "g_class" + 131 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 132 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 132 &&? G "g_class" + 132 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 133 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 133 &&? G "g_class" + 133 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 134 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 134 &&? G "g_class" + 134 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 135 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 135 &&? G "g_class" + 135 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 136 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 136 &&? G "g_class" + 136 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 137 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 137 &&? G "g_class" + 137 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 138 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 138 &&? G "g_class" + 138 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 139 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 139 &&? G "g_class" + 139 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 140 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 140 &&? G "g_class" + 140 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 141 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 141 &&? G "g_class" + 141 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 142 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 142 &&? G "g_class" + 142 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 143 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 143 &&? G "g_class" + 143 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 144 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 144 &&? G "g_class" + 144 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 145 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 145 &&? G "g_class" + 145 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 146 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 146 &&? G "g_class" + 146 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 147 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 147 &&? G "g_class" + 147 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 148 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 148 &&? G "g_class" + 148 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 149 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 149 &&? G "g_class" + 149 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 150 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 150 &&? G "g_class" + 150 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 151 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 151 &&? G "g_class" + 151 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 152 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 152 &&? G "g_class" + 152 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 153 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 153 &&? G "g_class" + 153 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 154 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 154 &&? G "g_class" + 154 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 155 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 155 &&? G "g_class" + 155 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 156 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 156 &&? G "g_class" + 156 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 157 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 157 &&? G "g_class" + 157 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 158 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 158 &&? G "g_class" + 158 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 159 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 159 &&? G "g_class" + 159 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 160 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 160 &&? G "g_class" + 160 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 161 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 161 &&? G "g_class" + 161 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 162 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 162 &&? G "g_class" + 162 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 163 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 163 &&? G "g_class" + 163 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 164 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 164 &&? G "g_class" + 164 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 165 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 165 &&? G "g_class" + 165 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 166 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 166 &&? G "g_class" + 166 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 167 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 167 &&? G "g_class" + 167 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 168 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 168 &&? G "g_class" + 168 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 169 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 169 &&? G "g_class" + 169 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 170 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 170 &&? G "g_class" + 170 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 171 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 171 &&? G "g_class" + 171 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 172 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 172 &&? G "g_class" + 172 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 173 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 173 &&? G "g_class" + 173 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 174 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 174 &&? G "g_class" + 174 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 175 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 175 &&? G "g_class" + 175 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 176 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 176 &&? G "g_class" + 176 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 177 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 177 &&? G "g_class" + 177 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 178 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 178 &&? G "g_class" + 178 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 179 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 179 &&? G "g_class" + 179 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 180 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 180 &&? G "g_class" + 180 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 181 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 181 &&? G "g_class" + 181 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 182 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 182 &&? G "g_class" + 182 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 183 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 183 &&? G "g_class" + 183 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 184 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 184 &&? G "g_class" + 184 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 185 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 185 &&? G "g_class" + 185 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 186 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 186 &&? G "g_class" + 186 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 187 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 187 &&? G "g_class" + 187 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 188 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 188 &&? G "g_class" + 188 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 189 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 189 &&? G "g_class" + 189 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 190 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 190 &&? G "g_class" + 190 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 191 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 191 &&? G "g_class" + 191 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 192 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 192 &&? G "g_class" + 192 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 193 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 193 &&? G "g_class" + 193 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 194 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 194 &&? G "g_class" + 194 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 195 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 195 &&? G "g_class" + 195 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 196 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 196 &&? G "g_class" + 196 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 197 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 197 &&? G "g_class" + 197 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 198 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 198 &&? G "g_class" + 198 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 199 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 199 &&? G "g_class" + 199 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 200 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 200 &&? G "g_class" + 200 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 201 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 201 &&? G "g_class" + 201 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 202 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 202 &&? G "g_class" + 202 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 203 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 203 &&? G "g_class" + 203 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 204 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 204 &&? G "g_class" + 204 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 205 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 205 &&? G "g_class" + 205 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 206 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 206 &&? G "g_class" + 206 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 207 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 207 &&? G "g_class" + 207 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 208 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 208 &&? G "g_class" + 208 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 209 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 209 &&? G "g_class" + 209 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 210 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 210 &&? G "g_class" + 210 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 211 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 211 &&? G "g_class" + 211 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 212 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 212 &&? G "g_class" + 212 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 213 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 213 &&? G "g_class" + 213 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 214 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 214 &&? G "g_class" + 214 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 215 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 215 &&? G "g_class" + 215 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 216 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 216 &&? G "g_class" + 216 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 217 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 217 &&? G "g_class" + 217 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 218 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 218 &&? G "g_class" + 218 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 219 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 219 &&? G "g_class" + 219 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 220 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 220 &&? G "g_class" + 220 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 221 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 221 &&? G "g_class" + 221 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 222 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 222 &&? G "g_class" + 222 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 223 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 223 &&? G "g_class" + 223 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 224 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 224 &&? G "g_class" + 224 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 225 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 225 &&? G "g_class" + 225 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 226 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 226 &&? G "g_class" + 226 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 227 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 227 &&? G "g_class" + 227 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 228 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 228 &&? G "g_class" + 228 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 229 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 229 &&? G "g_class" + 229 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 230 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 230 &&? G "g_class" + 230 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 231 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 231 &&? G "g_class" + 231 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 232 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 232 &&? G "g_class" + 232 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 233 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 233 &&? G "g_class" + 233 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 234 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 234 &&? G "g_class" + 234 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 235 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 235 &&? G "g_class" + 235 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 236 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 236 &&? G "g_class" + 236 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 237 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 237 &&? G "g_class" + 237 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 238 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 238 &&? G "g_class" + 238 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 239 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 239 &&? G "g_class" + 239 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 240 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 240 &&? G "g_class" + 240 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 241 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 241 &&? G "g_class" + 241 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 242 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 242 &&? G "g_class" + 242 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 243 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 243 &&? G "g_class" + 243 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 244 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 244 &&? G "g_class" + 244 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 245 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 245 &&? G "g_class" + 245 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 246 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 246 &&? G "g_class" + 246 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 247 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 247 &&? G "g_class" + 247 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 248 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 248 &&? G "g_class" + 248 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 249 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 249 &&? G "g_class" + 249 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 250 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 250 &&? G "g_class" + 250 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 251 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 251 &&? G "g_class" + 251 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 252 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 252 &&? G "g_class" + 252 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 253 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 253 &&? G "g_class" + 253 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 254 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 254 &&? G "g_class" + 254 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 64 ;;
     "$a" ::= G "g_class" + 255 ;;
     ASSERT (G "g_class$b" <=? G "g_class" + 255 &&? G "g_class" + 255 + 1 <=? G "g_class$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "malloc" [BV.add 64 (G "$n") 1] ;;
   (G "h_z" ::= G "ret_malloc" + 0 ;;
    G "h_z$b" ::= G "ret_malloc$b" ;;
    G "h_z$e" ::= G "ret_malloc$e") ;;
   IF (G "h_z" ==? 0) (
     G "h_nomem" ::= 1) (
     CALL "memcpy" [G "h_z" + 0, G "h_z$b", G "h_z$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "h_z" + G "$n" ;;
      ASSERT (G "h_z$b" <=? G "h_z" + G "$n" &&? G "h_z" + G "$n" + 1 <=? G "h_z$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     CALL "alloca" [4] ;;
     (G "h_v" ::= G "ret_alloca" + 0 ;;
      G "h_v$b" ::= G "ret_alloca$b" ;;
      G "h_v$e" ::= G "ret_alloca$e") ;;
     ("$v" ::= -1 ;;
      "$a" ::= G "h_v" + 0 ;;
      ASSERT (G "h_v$b" <=? G "h_v" + 0 &&? G "h_v" + 0 + 4 <=? G "h_v$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     CALL "num_i32" [G "h_z" + 0, G "h_z$b", G "h_z$e", G "h_v" + 0, G "h_v$b", G "h_v$e"] ;;
     G "h_r" ::= G "ret_num_i32")) ;;
  G "stk_top" ::= V "$sp"

def hex_digit_valueBody : Cmd :=
  "h" ::= V "h" + 9 * BV.band 32 1 (BV.ashr 32 (V "h") 6) ;;
  G "ret_hex_digit_value" ::= BV.cast 8 (BV.band 32 (V "h") 15) ;;
  RET

def num_i32Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("v" ::= 0 ;;
   "neg" ::= 0 ;;
   (("$a" ::= V "z" + 0 ;;
     ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
     "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
   IF (V "ch" ==? 45) (
     "neg" ::= 1 ;;
     "z" ::= V "z" + 1 ;;
     "z$b" ::= V "z$b" ;;
     "z$e" ::= V "z$e") (
     (("$a" ::= V "z" + 0 ;;
       ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
       "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
     IF (V "ch" ==? 43) (
       "z" ::= V "z" + 1 ;;
       "z$b" ::= V "z$b" ;;
       "z$e" ::= V "z$e") (
       "hx" ::= 0 ;;
       (("$a" ::= V "z" + 0 ;;
         ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
         "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
       WHEN (V "ch" ==? 48) (
         (("$a" ::= V "z" + 1 ;;
           ASSERT (V "z$b" <=? V "z" + 1 &&? V "z" + 1 + 1 <=? V "z$e") ;;
           "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
         IF (V "ch" ==? 120) (
           "hx" ::= 1) (
           (("$a" ::= V "z" + 1 ;;
             ASSERT (V "z$b" <=? V "z" + 1 &&? V "z" + 1 + 1 <=? V "z$e") ;;
             "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
           WHEN (V "ch" ==? 88) ("hx" ::= 1)) ;;
         WHEN (V "hx" ==? 1) (
           (("$a" ::= V "z" + 2 ;;
             ASSERT (V "z$b" <=? V "z" + 2 &&? V "z" + 2 + 1 <=? V "z$e") ;;
             "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
           ("$a" ::= G "g_class" + BV.cast 8 (V "ch") ;;
            ASSERT (G "g_class$b" <=? G "g_class" + BV.cast 8 (V "ch") &&? G "g_class" + BV.cast 8 (V "ch") + 1 <=? G "g_class$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (BV.band 32 (V "t") 8 ==? 0) ("hx" ::= 0))) ;;
       WHEN (V "hx" ==? 1) (
         CALL "alloca" [4] ;;
         ("uc" ::= G "ret_alloca" + 0 ;;
          "uc$b" ::= G "ret_alloca$b" ;;
          "uc$e" ::= G "ret_alloca$e") ;;
         ("$v" ::= 0 ;;
          "$a" ::= V "uc" + 0 ;;
          ASSERT (V "uc$b" <=? V "uc" + 0 &&? V "uc" + 0 + 4 <=? V "uc$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
         ("z" ::= V "z" + 2 ;;
          "z$b" ::= V "z$b" ;;
          "z$e" ::= V "z$e") ;;
         "go" ::= 1 ;;
         WHILE (V "go" ==? 1) (
           (("$a" ::= V "z" + 0 ;;
             ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
             "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
           IF (V "ch" ==? 48) (
             "z" ::= V "z" + 1 ;;
             "z$b" ::= V "z$b" ;;
             "z$e" ::= V "z$e") (
             "go" ::= 0)) ;;
         "i" ::= 0 ;;
         "go" ::= 1 ;;
         WHILE (V "go" ==? 1) (
           IF (V "i" <? 8) (
             (("$a" ::= V "z" + V "i" ;;
               ASSERT (V "z$b" <=? V "z" + V "i" &&? V "z" + V "i" + 1 <=? V "z$e") ;;
               "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
             ("$a" ::= G "g_class" + BV.cast 8 (V "ch") ;;
              ASSERT (G "g_class$b" <=? G "g_class" + BV.cast 8 (V "ch") &&? G "g_class" + BV.cast 8 (V "ch") + 1 <=? G "g_class$e") ;;
              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
             IF (BV.band 32 (V "t") 8 !=? 0) (
               ("$a" ::= V "uc" + 0 ;;
                ASSERT (V "uc$b" <=? V "uc" + 0 &&? V "uc" + 0 + 4 <=? V "uc$e") ;;
                "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               (("$a" ::= V "z" + V "i" ;;
                 ASSERT (V "z$b" <=? V "z" + V "i" &&? V "z" + V "i" + 1 <=? V "z$e") ;;
                 "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
               CALL "hex_digit_value" [V "ch"] ;;
               ("$v" ::= BV.add 32 (BV.mul 32 (V "a") 16) (G "ret_hex_digit_value") ;;
                "$a" ::= V "uc" + 0 ;;
                ASSERT (V "uc$b" <=? V "uc" + 0 &&? V "uc" + 0 + 4 <=? V "uc$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                SKIP) ;;
               "i" ::= V "i" + 1) (
               "go" ::= 0)) (
             "go" ::= 0)) ;;
         ("$a" ::= V "uc" + 0 ;;
          ASSERT (V "uc$b" <=? V "uc" + 0 &&? V "uc" + 0 + 4 <=? V "uc$e") ;;
          "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (BV.band 32 (V "a") 2147483648 ==? 0) (
           (("$a" ::= V "z" + V "i" ;;
             ASSERT (V "z$b" <=? V "z" + V "i" &&? V "z" + V "i" + 1 <=? V "z$e") ;;
             "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
           ("$a" ::= G "g_class" + BV.cast 8 (V "ch") ;;
            ASSERT (G "g_class$b" <=? G "g_class" + BV.cast 8 (V "ch") &&? G "g_class" + BV.cast 8 (V "ch") + 1 <=? G "g_class$e") ;;
            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (BV.band 32 (V "t") 8 ==? 0) (
             CALL "memcpy" [V "out" + 0, V "out$b", V "out$e", V "uc" + 0, V "uc$b", V "uc$e", 4] ;;
             G "ret_num_i32" ::= 1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET)) ;;
         G "ret_num_i32" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET))) ;;
   (("$a" ::= V "z" + 0 ;;
     ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
     "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
   ("$a" ::= G "g_class" + BV.cast 8 (V "ch") ;;
    ASSERT (G "g_class$b" <=? G "g_class" + BV.cast 8 (V "ch") &&? G "g_class" + BV.cast 8 (V "ch") + 1 <=? G "g_class$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (BV.band 32 (V "t") 4 ==? 0) (
     G "ret_num_i32" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     (("$a" ::= V "z" + 0 ;;
       ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
       "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
     IF (V "ch" ==? 48) (
       "z" ::= V "z" + 1 ;;
       "z$b" ::= V "z$b" ;;
       "z$e" ::= V "z$e") (
       "go" ::= 0)) ;;
   "i" ::= 0 ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     IF (V "i" <? 11) (
       (("$a" ::= V "z" + V "i" ;;
         ASSERT (V "z$b" <=? V "z" + V "i" &&? V "z" + V "i" + 1 <=? V "z$e") ;;
         "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
       "c" ::= V "ch" - 48 ;;
       IF (V "c" >=? 0 &&? V "c" <=? 9) (
         "v" ::= V "v" * 10 + V "c" ;;
         "i" ::= V "i" + 1) (
         "go" ::= 0)) (
       "go" ::= 0)) ;;
   WHEN (V "i" >? 10) (
     G "ret_num_i32" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "v" - V "neg" >? 2147483647) (
     G "ret_num_i32" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "neg" !=? 0) ("v" ::= -V "v") ;;
   ("$v" ::= BV.cast 32 (V "v") ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_num_i32" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- Reads a 32-bit integer with `num_i32` of the library code from the
input, copied into a zero-terminated buffer of `n + 1` bytes (checked for
NULL); the result cell starts at -1. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_hex_digit_value" : GVar), ("ret_cmp_limit" : GVar), ("ret_num_i64" : GVar), ("ret_num_i32" : GVar), ("ret_hex_to_bytes" : GVar), ("ret_hex_to_bytes$b" : GVar), ("ret_hex_to_bytes$e" : GVar), ("g_class" : GVar), ("g_class$b" : GVar), ("g_class$e" : GVar), ("g_limit" : GVar), ("g_limit$b" : GVar), ("g_limit$e" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("h_z" : GVar), ("h_z$b" : GVar), ("h_z$e" : GVar), ("h_v" : GVar), ("h_v$b" : GVar), ("h_v$e" : GVar)]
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
    ("main", proc [] ["$a", "$v", "$sp"] mainBody),
    ("hex_digit_value", proc ["h"] ["$a", "$v"] hex_digit_valueBody),
    ("num_i32", proc ["z", "z$b", "z$e", "out", "out$b", "out$e"] ["v", "i", "c", "neg", "ch", "t", "a", "go", "hx", "uc", "uc$b", "uc$e", "$a", "$v", "$sp"] num_i32Body)]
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

end LHL.Bench.Memsafe.T512
