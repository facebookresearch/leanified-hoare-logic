/-
  memsafe benchmark `memsafe_7005`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7005Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7005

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
  (CALL "calloc" [1, 6048] ;;
   ("s" ::= G "ret_calloc" + 0 ;;
    "s$b" ::= G "ret_calloc$b" ;;
    "s$e" ::= G "ret_calloc$e") ;;
   ("$v" ::= 1 ;;
    "$a" ::= V "s" + 13 ;;
    ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= V "s" + 14 ;;
    ASSERT (V "s$b" <=? V "s" + 14 &&? V "s" + 14 + 1 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 131082 ;;
    "$a" ::= V "s" + 16 ;;
    ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 4 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 16777215 ;;
    "$a" ::= V "s" + 20 ;;
    ASSERT (V "s$b" <=? V "s" + 20 &&? V "s" + 20 + 4 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 33685514 ;;
    "$a" ::= V "s" + 24 ;;
    ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 4 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 1500 ;;
    "$a" ::= V "s" + 144 ;;
    ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 1500 ;;
    "$a" ::= V "s" + 148 ;;
    ASSERT (V "s$b" <=? V "s" + 148 &&? V "s" + 148 + 4 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("cf" ::= V "s" + 168 ;;
    "cf$b" ::= V "s$b" ;;
    "cf$e" ::= V "s$e") ;;
   ("$v" ::= V "cf" ;;
    "$a" ::= V "s" + (168 + 8) ;;
    ASSERT (V "s$b" <=? V "s" + (168 + 8) &&? V "s" + (168 + 8) + 8 <=? V "s$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
    "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$v" ::= V "cf" ;;
    "$a" ::= V "s" + 168 ;;
    ASSERT (V "s$b" <=? V "s" + 168 &&? V "s" + 168 + 8 <=? V "s$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
    "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("cf" ::= V "s" + 184 ;;
    "cf$b" ::= V "s$b" ;;
    "cf$e" ::= V "s$e") ;;
   ("$v" ::= V "cf" ;;
    "$a" ::= V "s" + (184 + 8) ;;
    ASSERT (V "s$b" <=? V "s" + (184 + 8) &&? V "s" + (184 + 8) + 8 <=? V "s$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
    "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$v" ::= V "cf" ;;
    "$a" ::= V "s" + 184 ;;
    ASSERT (V "s$b" <=? V "s" + 184 &&? V "s" + 184 + 8 <=? V "s$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
    "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("cf" ::= V "s" + 248 ;;
    "cf$b" ::= V "s$b" ;;
    "cf$e" ::= V "s$e") ;;
   ("$v" ::= V "cf" ;;
    "$a" ::= V "s" + (248 + 8) ;;
    ASSERT (V "s$b" <=? V "s" + (248 + 8) &&? V "s" + (248 + 8) + 8 <=? V "s$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
    "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   "$v" ::= V "cf" ;;
   "$a" ::= V "s" + 248 ;;
   ASSERT (V "s$b" <=? V "s" + 248 &&? V "s" + 248 + 8 <=? V "s$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "cf$b" ;;
   "mend"⟦V "$a"⟧ ::= V "cf$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  (G "h_s" ::= V "s" + 0 ;;
   G "h_s$b" ::= V "s$b" ;;
   G "h_s$e" ::= V "s$e") ;;
  CALL "calloc" [64, 8] ;;
  (G "h_lg" ::= G "ret_calloc" + 0 ;;
   G "h_lg$b" ::= G "ret_calloc$b" ;;
   G "h_lg$e" ::= G "ret_calloc$e") ;;
  CALL "malloc" [6] ;;
  ("hw" ::= G "ret_malloc" + 0 ;;
   "hw$b" ::= G "ret_malloc$b" ;;
   "hw$e" ::= G "ret_malloc$e") ;;
  CALL "malloc" [6] ;;
  ("out" ::= G "ret_malloc" + 0 ;;
   "out$b" ::= G "ret_malloc$b" ;;
   "out$e" ::= G "ret_malloc$e") ;;
  "k" ::= 0 ;;
  "pos" ::= 0 ;;
  WHILE (V "pos" + 3 <=? G "$n" &&? V "k" <? 32) (
    ("$a" ::= G "$in" + V "pos" ;;
     ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (V "pos" + 1) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1) &&? G "$in" + (V "pos" + 1) + 1 <=? G "$in$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (V "pos" + 2) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 2) &&? G "$in" + (V "pos" + 2) + 1 <=? G "$in$e") ;;
     "e" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= 2 ;;
     "$a" ::= V "hw" + 0 ;;
     ASSERT (V "hw$b" <=? V "hw" + 0 &&? V "hw" + 0 + 1 <=? V "hw$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "hw" + 1 ;;
     ASSERT (V "hw$b" <=? V "hw" + 1 &&? V "hw" + 1 + 1 <=? V "hw$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "hw" + 2 ;;
     ASSERT (V "hw$b" <=? V "hw" + 2 &&? V "hw" + 2 + 1 <=? V "hw$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "hw" + 3 ;;
     ASSERT (V "hw$b" <=? V "hw" + 3 &&? V "hw" + 3 + 1 <=? V "hw$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "hw" + 4 ;;
     ASSERT (V "hw$b" <=? V "hw" + 4 &&? V "hw" + 4 + 1 <=? V "hw$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= V "e" ;;
     "$a" ::= V "hw" + 5 ;;
     ASSERT (V "hw$b" <=? V "hw" + 5 &&? V "hw" + 5 + 1 <=? V "hw$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    CALL "memset" [V "out" + 0, V "out$b", V "out$e", 0, 6] ;;
    IF (V "b" ==? 0) (
      "ip" ::= 0) (
      IF (V "b" ==? 1) (
        "ip" ::= 4294967295) (
        IF (V "b" ==? 2) (
          "ip" ::= 4278321162) (
          IF (V "b" ==? 3) ("ip" ::= 16973834) ("ip" ::= V "b" % 32 * 16777216 + 131082)))) ;;
    IF (V "c" % 2 ==? 1) (
      CALL "nb_learn" [V "s" + 0, V "s$b", V "s$e", V "ip", V "hw" + 0, V "hw$b", V "hw$e"] ;;
      "$v" ::= -1 ;;
      "$a" ::= G "h_lg" + 16 * V "k" ;;
      ASSERT (G "h_lg$b" <=? G "h_lg" + 16 * V "k" &&? G "h_lg" + 16 * V "k" + 8 <=? G "h_lg$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) (
      CALL "nb_lookup" [V "s" + 0, V "s$b", V "s$e", V "ip", V "out" + 0, V "out$b", V "out$e"] ;;
      "$v" ::= G "ret_nb_lookup" ;;
      "$a" ::= G "h_lg" + 16 * V "k" ;;
      ASSERT (G "h_lg$b" <=? G "h_lg" + 16 * V "k" &&? G "h_lg" + 16 * V "k" + 8 <=? G "h_lg$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
    "x" ::= 0 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? 6) (
      ("$a" ::= V "out" + V "i" ;;
       ASSERT (V "out$b" <=? V "out" + V "i" &&? V "out" + V "i" + 1 <=? V "out$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
      "x" ::= V "x" * 256 + V "t" ;;
      "i" ::= V "i" + 1) ;;
    ("$v" ::= V "x" ;;
     "$a" ::= G "h_lg" + (16 * V "k" + 8) ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + (16 * V "k" + 8) &&? G "h_lg" + (16 * V "k" + 8) + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "pos" ::= V "pos" + 3 ;;
    "k" ::= V "k" + 1) ;;
  G "h_k" ::= V "k"

def nb_learnBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((("$a" ::= V "s" + 20 ;;
     ASSERT (V "s$b" <=? V "s" + 20 &&? V "s" + 20 + 4 <=? V "s$e") ;;
     "mk" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$a" ::= V "s" + 16 ;;
     ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 4 <=? V "s$e") ;;
     "na" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "bc" ::= BV.bor 32 (BV.compl 32 (V "mk")) (V "na")) ;;
   ("t" ::= V "s" + 5128 ;;
    "t$b" ::= V "s$b" ;;
    "t$e" ::= V "s$e") ;;
   (CALL "alloca" [18] ;;
    "es" ::= G "ret_alloca" + 0 ;;
    "es$b" ::= G "ret_alloca$b" ;;
    "es$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [16] ;;
    "as" ::= G "ret_alloca" + 0 ;;
    "as$b" ::= G "ret_alloca$b" ;;
    "as$e" ::= G "ret_alloca$e") ;;
   WHEN (V "ip" ==? 0 ||? V "ip" ==? 4294967295 ||? V "ip" ==? V "bc") (
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 16) (
     (("$a" ::= V "t" + 0 ;;
       "$v" ::= 448 ;;
       ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      "$a" ::= V "q" + 28 * V "i" ;;
      "$v" ::= 28 ;;
      ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$a" ::= V "q" + 14 ;;
      ASSERT (V "q$b" <=? V "q" + 14 &&? V "q" + 14 + 4 <=? V "q$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" ==? V "ip") (
       (("$a" ::= V "t" + 0 ;;
         "$v" ::= 448 ;;
         ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        "$a" ::= V "q" + 28 * V "i" ;;
        "$v" ::= 28 ;;
        ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
        "q" ::= V "$a" ;;
        "q$b" ::= V "$a" ;;
        "q$e" ::= V "$a" + V "$v") ;;
       ("r" ::= V "q" + 8 ;;
        "r$b" ::= V "q$b" ;;
        "r$e" ::= V "q$e") ;;
       CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "hw" + 0, V "hw$b", V "hw$e", 6] ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "i" ::= V "i" + 1) ;;
   (("$a" ::= V "t" + 448 ;;
     ASSERT (V "t$b" <=? V "t" + 448 &&? V "t" + 448 + 4 <=? V "t$e") ;;
     "nv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "nv" >=? 2147483648) ("nv" ::= V "nv" - 4294967296)) ;;
   (("$a" ::= V "t" + 0 ;;
     "$v" ::= 448 ;;
     ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    "$a" ::= V "q" + 28 * V "nv" ;;
    "$v" ::= 28 ;;
    ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
    "q" ::= V "$a" ;;
    "q$b" ::= V "$a" ;;
    "q$e" ::= V "$a" + V "$v") ;;
   ("$v" ::= V "ip" ;;
    "$a" ::= V "q" + 14 ;;
    ASSERT (V "q$b" <=? V "q" + 14 &&? V "q" + 14 + 4 <=? V "q$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   (("$a" ::= V "t" + 448 ;;
     ASSERT (V "t$b" <=? V "t" + 448 &&? V "t" + 448 + 4 <=? V "t$e") ;;
     "nv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "nv" >=? 2147483648) ("nv" ::= V "nv" - 4294967296)) ;;
   (("$a" ::= V "t" + 0 ;;
     "$v" ::= 448 ;;
     ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    "$a" ::= V "q" + 28 * V "nv" ;;
    "$v" ::= 28 ;;
    ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
    "q" ::= V "$a" ;;
    "q$b" ::= V "$a" ;;
    "q$e" ::= V "$a" + V "$v") ;;
   ("r" ::= V "q" + 8 ;;
    "r$b" ::= V "q$b" ;;
    "r$e" ::= V "q$e") ;;
   CALL "memcpy" [V "r" + 0, V "r$b", V "r$e", V "hw" + 0, V "hw$b", V "hw$e", 6] ;;
   (("$a" ::= V "t" + 448 ;;
     ASSERT (V "t$b" <=? V "t" + 448 &&? V "t" + 448 + 4 <=? V "t$e") ;;
     "nv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "nv" >=? 2147483648) ("nv" ::= V "nv" - 4294967296)) ;;
   "$v" ::= (V "nv" + 1) % 16 ;;
   "$a" ::= V "t" + 448 ;;
   ASSERT (V "t$b" <=? V "t" + 448 &&? V "t" + 448 + 4 <=? V "t$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "stk_top" ::= V "$sp"

def nb_lookupBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((("$a" ::= V "s" + 20 ;;
     ASSERT (V "s$b" <=? V "s" + 20 &&? V "s" + 20 + 4 <=? V "s$e") ;;
     "mk" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$a" ::= V "s" + 16 ;;
     ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 4 <=? V "s$e") ;;
     "na" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "bc" ::= BV.bor 32 (BV.compl 32 (V "mk")) (V "na")) ;;
   ("t" ::= V "s" + 5128 ;;
    "t$b" ::= V "s$b" ;;
    "t$e" ::= V "s$e") ;;
   (CALL "alloca" [18] ;;
    "es" ::= G "ret_alloca" + 0 ;;
    "es$b" ::= G "ret_alloca$b" ;;
    "es$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [16] ;;
    "as" ::= G "ret_alloca" + 0 ;;
    "as$b" ::= G "ret_alloca$b" ;;
    "as$e" ::= G "ret_alloca$e") ;;
   WHEN (V "ip" ==? 0 ||? V "ip" ==? 4294967295 ||? V "ip" ==? V "bc") (
     CALL "memset" [V "out" + 0, V "out$b", V "out$e", 255, 6] ;;
     G "ret_nb_lookup" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 16) (
     (("$a" ::= V "t" + 0 ;;
       "$v" ::= 448 ;;
       ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      "$a" ::= V "q" + 28 * V "i" ;;
      "$v" ::= 28 ;;
      ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
      "q" ::= V "$a" ;;
      "q$b" ::= V "$a" ;;
      "q$e" ::= V "$a" + V "$v") ;;
     ("$a" ::= V "q" + 14 ;;
      ASSERT (V "q$b" <=? V "q" + 14 &&? V "q" + 14 + 4 <=? V "q$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" ==? V "ip") (
       (("$a" ::= V "t" + 0 ;;
         "$v" ::= 448 ;;
         ASSERT (V "$v" >=? 0 &&? V "t$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "t$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        "$a" ::= V "q" + 28 * V "i" ;;
        "$v" ::= 28 ;;
        ASSERT (V "$v" >=? 0 &&? V "q$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "q$e") ;;
        "q" ::= V "$a" ;;
        "q$b" ::= V "$a" ;;
        "q$e" ::= V "$a" + V "$v") ;;
       ("r" ::= V "q" + 8 ;;
        "r$b" ::= V "q$b" ;;
        "r$e" ::= V "q$e") ;;
       CALL "memcpy" [V "out" + 0, V "out$b", V "out$e", V "r" + 0, V "r$b", V "r$e", 6] ;;
       G "ret_nb_lookup" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "i" ::= V "i" + 1) ;;
   G "ret_nb_lookup" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- The 32-bit neighbour cache (`nb_learn`, `nb_lookup` of
the library code) of a fresh context. The harness reads commands of
three bytes: an odd first byte learns, an even one looks up (into a 6-byte
buffer), the address chosen by the second byte among 0, all-ones, the
broadcast address, an address off the network and 32 addresses on it, the
hardware address ending with the third byte. The log `h_lg` holds per
command the result and the six bytes looked up. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_nb_learn" : GVar), ("ret_nb_lookup" : GVar), ("h_k" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar)]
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
    ("main", proc [] [("k" : Var), ("pos" : Var), ("c" : Var), ("b" : Var), ("e" : Var), ("ip" : Var), ("x" : Var), ("t" : Var), ("i" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("hw" : Var), ("hw$b" : Var), ("hw$e" : Var), ("out" : Var), ("out$b" : Var), ("out$e" : Var), ("$a" : Var), ("$v" : Var)] mainBody),
    ("nb_learn", proc ["s", "s$b", "s$e", "ip", "hw", "hw$b", "hw$e"] [("mk" : Var), ("na" : Var), ("bc" : Var), ("i" : Var), ("x" : Var), ("nv" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("es" : Var), ("es$b" : Var), ("es$e" : Var), ("as" : Var), ("as$b" : Var), ("as$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] nb_learnBody),
    ("nb_lookup", proc ["s", "s$b", "s$e", "ip", "out", "out$b", "out$e"] [("mk" : Var), ("na" : Var), ("bc" : Var), ("i" : Var), ("x" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("es" : Var), ("es$b" : Var), ("es$e" : Var), ("as" : Var), ("as$b" : Var), ("as$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] nb_lookupBody)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `65536` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 65536 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T7005
