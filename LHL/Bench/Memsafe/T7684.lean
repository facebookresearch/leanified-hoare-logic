/-
  memsafe benchmark `memsafe_7684`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7684Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7684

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
  CALL "calloc" [120, 8] ;;
  (G "h_lg" ::= G "ret_calloc" + 0 ;;
   G "h_lg$b" ::= G "ret_calloc$b" ;;
   G "h_lg$e" ::= G "ret_calloc$e") ;;
  CALL "calloc" [4, 8] ;;
  ("sl" ::= G "ret_calloc" + 0 ;;
   "sl$b" ::= G "ret_calloc$b" ;;
   "sl$e" ::= G "ret_calloc$e") ;;
  (G "h_sl" ::= V "sl" + 0 ;;
   G "h_sl$b" ::= V "sl$b" ;;
   G "h_sl$e" ::= V "sl$e") ;;
  "pos" ::= 0 ;;
  "k" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "pos" <? G "$n" &&? V "k" <? 24) (
    ("$a" ::= G "$in" + V "pos" ;;
     ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "op" ::= V "c" % 6 ;;
    "i" ::= V "c" / 8 % 4 ;;
    "j" ::= V "c" / 32 % 4 ;;
    ("$a" ::= V "sl" + 8 * V "i" ;;
     ASSERT (V "sl$b" <=? V "sl" + 8 * V "i" &&? V "sl" + 8 * V "i" + 8 <=? V "sl$e") ;;
     "mi" ::= A "mem" (V "$a") ;;
     "mi$b" ::= A "mbase" (V "$a") ;;
     "mi$e" ::= A "mend" (V "$a")) ;;
    IF (V "op" ==? 0) (
      WHEN (V "mi" ==? 0) (
        CALL "pb_get" [V "s" + 0, V "s$b", V "s$e"] ;;
        ("mi" ::= G "ret_pb_get" + 0 ;;
         "mi$b" ::= G "ret_pb_get$b" ;;
         "mi$e" ::= G "ret_pb_get$e") ;;
        "$v" ::= V "mi" ;;
        "$a" ::= V "sl" + 8 * V "i" ;;
        ASSERT (V "sl$b" <=? V "sl" + 8 * V "i" &&? V "sl" + 8 * V "i" + 8 <=? V "sl$e") ;;
        "mbase"⟦V "$a"⟧ ::= V "mi$b" ;;
        "mend"⟦V "$a"⟧ ::= V "mi$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP) ;;
      "pos" ::= V "pos" + 1) (
      IF (V "op" ==? 1) (
        WHEN (V "mi" !=? 0) (
          CALL "pb_put" [V "mi" + 0, V "mi$b", V "mi$e"] ;;
          ("z" ::= 0 ;;
           "z$b" ::= 0 ;;
           "z$e" ::= 0) ;;
          ("$v" ::= V "z" ;;
           "$a" ::= V "sl" + 8 * V "i" ;;
           ASSERT (V "sl$b" <=? V "sl" + 8 * V "i" &&? V "sl" + 8 * V "i" + 8 <=? V "sl$e") ;;
           "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
           "mend"⟦V "$a"⟧ ::= V "z$e" ;;
           "mem"⟦V "$a"⟧ ::= V "$v" ;;
           "mem"⟦V "$a" + 1⟧ ::= 0 ;;
           "mem"⟦V "$a" + 2⟧ ::= 0 ;;
           "mem"⟦V "$a" + 3⟧ ::= 0 ;;
           "mem"⟦V "$a" + 4⟧ ::= 0 ;;
           "mem"⟦V "$a" + 5⟧ ::= 0 ;;
           "mem"⟦V "$a" + 6⟧ ::= 0 ;;
           "mem"⟦V "$a" + 7⟧ ::= 0 ;;
           SKIP) ;;
          "mi" ::= 0 ;;
          "mi$b" ::= 0 ;;
          "mi$e" ::= 0) ;;
        "pos" ::= V "pos" + 1) (
        IF (V "op" ==? 3) (
          WHEN (V "i" !=? V "j" &&? V "mi" !=? 0) (
            ("$a" ::= V "sl" + 8 * V "j" ;;
             ASSERT (V "sl$b" <=? V "sl" + 8 * V "j" &&? V "sl" + 8 * V "j" + 8 <=? V "sl$e") ;;
             "mj" ::= A "mem" (V "$a") ;;
             "mj$b" ::= A "mbase" (V "$a") ;;
             "mj$e" ::= A "mend" (V "$a")) ;;
            WHEN (V "mj" !=? 0) (
              CALL "pb_join" [V "mi" + 0, V "mi$b", V "mi$e", V "mj" + 0, V "mj$b", V "mj$e"] ;;
              ("z" ::= 0 ;;
               "z$b" ::= 0 ;;
               "z$e" ::= 0) ;;
              "$v" ::= V "z" ;;
              "$a" ::= V "sl" + 8 * V "j" ;;
              ASSERT (V "sl$b" <=? V "sl" + 8 * V "j" &&? V "sl" + 8 * V "j" + 8 <=? V "sl$e") ;;
              "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
              "mend"⟦V "$a"⟧ ::= V "z$e" ;;
              "mem"⟦V "$a"⟧ ::= V "$v" ;;
              "mem"⟦V "$a" + 1⟧ ::= 0 ;;
              "mem"⟦V "$a" + 2⟧ ::= 0 ;;
              "mem"⟦V "$a" + 3⟧ ::= 0 ;;
              "mem"⟦V "$a" + 4⟧ ::= 0 ;;
              "mem"⟦V "$a" + 5⟧ ::= 0 ;;
              "mem"⟦V "$a" + 6⟧ ::= 0 ;;
              "mem"⟦V "$a" + 7⟧ ::= 0 ;;
              SKIP)) ;;
          "pos" ::= V "pos" + 1) (
          IF (G "$n" <? V "pos" + 2) (
            "go" ::= 0) (
            ("$a" ::= G "$in" + (V "pos" + 1) ;;
             ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1) &&? G "$in" + (V "pos" + 1) + 1 <=? G "$in$e") ;;
             "b" ::= A "mem" (V "$a") + 256 * 0) ;;
            IF (V "op" ==? 2) (
              WHEN (V "mi" !=? 0) (
                CALL "pb_grow" [V "mi" + 0, V "mi$b", V "mi$e", 16 * V "b"]) ;;
              "pos" ::= V "pos" + 2) (
              IF (V "op" ==? 4) (
                WHEN (V "mi" !=? 0) (
                  IF (V "b" >=? 128) ("a" ::= V "b" - 256) ("a" ::= V "b") ;;
                  (("$a" ::= V "mi" + 56 ;;
                    ASSERT (V "mi$b" <=? V "mi" + 56 &&? V "mi" + 56 + 4 <=? V "mi$e") ;;
                    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
                  WHEN (V "l" <? V "a") ("a" ::= V "l") ;;
                  (("$a" ::= V "mi" + 56 ;;
                    ASSERT (V "mi$b" <=? V "mi" + 56 &&? V "mi" + 56 + 4 <=? V "mi$e") ;;
                    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
                  WHEN (V "a" <? -V "l") ("a" ::= -V "l") ;;
                  CALL "pb_trim" [V "mi" + 0, V "mi$b", V "mi$e", V "a"]) ;;
                "pos" ::= V "pos" + 2) (
                "w" ::= V "b" % 32 ;;
                IF (G "$n" <? V "pos" + 2 + V "w") (
                  "go" ::= 0) (
                  WHEN (V "mi" !=? 0) (
                    (("$a" ::= V "mi" + 32 ;;
                      ASSERT (V "mi$b" <=? V "mi" + 32 &&? V "mi" + 32 + 4 <=? V "mi$e") ;;
                      "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     IF (BV.band 32 (V "f") 1 !=? 0) (
                       ("$a" ::= V "mi" + 88 ;;
                        ASSERT (V "mi$b" <=? V "mi" + 88 &&? V "mi" + 88 + 8 <=? V "mi$e") ;;
                        "e" ::= A "mem" (V "$a") ;;
                        "e$b" ::= A "mbase" (V "$a") ;;
                        "e$e" ::= A "mend" (V "$a")) ;;
                       (("$a" ::= V "mi" + 36 ;;
                         ASSERT (V "mi$b" <=? V "mi" + 36 &&? V "mi" + 36 + 4 <=? V "mi$e") ;;
                         "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                        WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
                       ("$a" ::= V "mi" + 48 ;;
                        ASSERT (V "mi$b" <=? V "mi" + 48 &&? V "mi" + 48 + 8 <=? V "mi$e") ;;
                        "d" ::= A "mem" (V "$a") ;;
                        "d$b" ::= A "mbase" (V "$a") ;;
                        "d$e" ::= A "mend" (V "$a")) ;;
                       "fr" ::= V "e" + V "sz" - V "d") (
                       (("$a" ::= V "mi" + 36 ;;
                         ASSERT (V "mi$b" <=? V "mi" + 36 &&? V "mi" + 36 + 4 <=? V "mi$e") ;;
                         "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                        WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
                       ("$a" ::= V "mi" + 48 ;;
                        ASSERT (V "mi$b" <=? V "mi" + 48 &&? V "mi" + 48 + 8 <=? V "mi$e") ;;
                        "d" ::= A "mem" (V "$a") ;;
                        "d$b" ::= A "mbase" (V "$a") ;;
                        "d$e" ::= A "mend" (V "$a")) ;;
                       "fr" ::= V "mi" + 96 + V "sz" - V "d")) ;;
                    (("$a" ::= V "mi" + 56 ;;
                      ASSERT (V "mi$b" <=? V "mi" + 56 &&? V "mi" + 56 + 4 <=? V "mi$e") ;;
                      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
                    "fr" ::= V "fr" - V "l" ;;
                    WHEN (V "fr" <? V "w") ("w" ::= V "fr") ;;
                    ("$a" ::= V "mi" + 48 ;;
                     ASSERT (V "mi$b" <=? V "mi" + 48 &&? V "mi" + 48 + 8 <=? V "mi$e") ;;
                     "d" ::= A "mem" (V "$a") ;;
                     "d$b" ::= A "mbase" (V "$a") ;;
                     "d$e" ::= A "mend" (V "$a")) ;;
                    (("$a" ::= V "mi" + 56 ;;
                      ASSERT (V "mi$b" <=? V "mi" + 56 &&? V "mi" + 56 + 4 <=? V "mi$e") ;;
                      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
                    ("t" ::= V "d" + V "l" ;;
                     "t$b" ::= V "d$b" ;;
                     "t$e" ::= V "d$e") ;;
                    ("y" ::= G "$in" + (V "pos" + 2) ;;
                     "y$b" ::= G "$in$b" ;;
                     "y$e" ::= G "$in$e") ;;
                    CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "y" + 0, V "y$b", V "y$e", V "w"] ;;
                    (("$a" ::= V "mi" + 56 ;;
                      ASSERT (V "mi$b" <=? V "mi" + 56 &&? V "mi" + 56 + 4 <=? V "mi$e") ;;
                      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
                    "$v" ::= V "l" + V "w" ;;
                    "$a" ::= V "mi" + 56 ;;
                    ASSERT (V "mi$b" <=? V "mi" + 56 &&? V "mi" + 56 + 4 <=? V "mi$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    SKIP) ;;
                  "pos" ::= V "pos" + 2 + V "b" % 32))))))) ;;
    WHEN (V "go" ==? 1) (
      ("$v" ::= V "op" ;;
       "$a" ::= G "h_lg" + 40 * V "k" ;;
       ASSERT (G "h_lg$b" <=? G "h_lg" + 40 * V "k" &&? G "h_lg" + 40 * V "k" + 8 <=? G "h_lg$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$a" ::= V "sl" + 8 * V "i" ;;
       ASSERT (V "sl$b" <=? V "sl" + 8 * V "i" &&? V "sl" + 8 * V "i" + 8 <=? V "sl$e") ;;
       "mi" ::= A "mem" (V "$a") ;;
       "mi$b" ::= A "mbase" (V "$a") ;;
       "mi$e" ::= A "mend" (V "$a")) ;;
      IF (V "mi" ==? 0) (
        ("$v" ::= -1 ;;
         "$a" ::= G "h_lg" + (40 * V "k" + 8) ;;
         ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * V "k" + 8) &&? G "h_lg" + (40 * V "k" + 8) + 8 <=? G "h_lg$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        ("$v" ::= -1 ;;
         "$a" ::= G "h_lg" + (40 * V "k" + 16) ;;
         ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * V "k" + 16) &&? G "h_lg" + (40 * V "k" + 16) + 8 <=? G "h_lg$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        "$v" ::= -1 ;;
        "$a" ::= G "h_lg" + (40 * V "k" + 24) ;;
        ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * V "k" + 24) &&? G "h_lg" + (40 * V "k" + 24) + 8 <=? G "h_lg$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) (
        (("$a" ::= V "mi" + 56 ;;
          ASSERT (V "mi$b" <=? V "mi" + 56 &&? V "mi" + 56 + 4 <=? V "mi$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
        ("$v" ::= V "x" ;;
         "$a" ::= G "h_lg" + (40 * V "k" + 8) ;;
         ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * V "k" + 8) &&? G "h_lg" + (40 * V "k" + 8) + 8 <=? G "h_lg$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        (("$a" ::= V "mi" + 36 ;;
          ASSERT (V "mi$b" <=? V "mi" + 36 &&? V "mi" + 36 + 4 <=? V "mi$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
        ("$v" ::= V "x" ;;
         "$a" ::= G "h_lg" + (40 * V "k" + 16) ;;
         ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * V "k" + 16) &&? G "h_lg" + (40 * V "k" + 16) + 8 <=? G "h_lg$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        (("$a" ::= V "mi" + 32 ;;
          ASSERT (V "mi$b" <=? V "mi" + 32 &&? V "mi" + 32 + 4 <=? V "mi$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
        "$v" ::= V "x" ;;
        "$a" ::= G "h_lg" + (40 * V "k" + 24) ;;
        ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * V "k" + 24) &&? G "h_lg" + (40 * V "k" + 24) + 8 <=? G "h_lg$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
      (("$a" ::= V "s" + 200 ;;
        ASSERT (V "s$b" <=? V "s" + 200 &&? V "s" + 200 + 4 <=? V "s$e") ;;
        "na" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "na" >=? 2147483648) ("na" ::= V "na" - 4294967296)) ;;
      ("$v" ::= V "na" ;;
       "$a" ::= G "h_lg" + (40 * V "k" + 32) ;;
       ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * V "k" + 32) &&? G "h_lg" + (40 * V "k" + 32) + 8 <=? G "h_lg$e") ;;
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
  G "h_k" ::= V "k"

def pb_getBody : Cmd :=
  "fl" ::= 0 ;;
  ("$a" ::= V "s" + 168 ;;
   ASSERT (V "s$b" <=? V "s" + 168 &&? V "s" + 168 + 8 <=? V "s$e") ;;
   "f" ::= A "mem" (V "$a") ;;
   "f$b" ::= A "mbase" (V "$a") ;;
   "f$e" ::= A "mend" (V "$a")) ;;
  IF (V "f" ==? V "s" + 168) (
    (("$a" ::= V "s" + 144 ;;
      ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
      "mtu" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "mtu" >=? 2147483648) ("mtu" ::= V "mtu" - 4294967296)) ;;
    CALL "g_alloc" [BV.add 64 160 (BV.cast 64 (V "mtu"))] ;;
    ("m" ::= G "ret_g_alloc" + 0 ;;
     "m$b" ::= G "ret_g_alloc$b" ;;
     "m$e" ::= G "ret_g_alloc$e") ;;
    (("$a" ::= V "s" + 200 ;;
      ASSERT (V "s$b" <=? V "s" + 200 &&? V "s" + 200 + 4 <=? V "s$e") ;;
      "na" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "na" >=? 2147483648) ("na" ::= V "na" - 4294967296)) ;;
    ("$v" ::= V "na" + 1 ;;
     "$a" ::= V "s" + 200 ;;
     ASSERT (V "s$b" <=? V "s" + 200 &&? V "s" + 200 + 4 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 200 ;;
      ASSERT (V "s$b" <=? V "s" + 200 &&? V "s" + 200 + 4 <=? V "s$e") ;;
      "na" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "na" >=? 2147483648) ("na" ::= V "na" - 4294967296)) ;;
    WHEN (V "na" >? 30) ("fl" ::= 8) ;;
    "$v" ::= V "s" ;;
    "$a" ::= V "m" + 64 ;;
    ASSERT (V "m$b" <=? V "m" + 64 &&? V "m" + 64 + 8 <=? V "m$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "s$b" ;;
    "mend"⟦V "$a"⟧ ::= V "s$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) (
    ("$a" ::= V "s" + 168 ;;
     ASSERT (V "s$b" <=? V "s" + 168 &&? V "s" + 168 + 8 <=? V "s$e") ;;
     "m" ::= A "mem" (V "$a") ;;
     "m$b" ::= A "mbase" (V "$a") ;;
     "m$e" ::= A "mend" (V "$a")) ;;
    CALL "ring_del" [V "m" + 0, V "m$b", V "m$e"]) ;;
  ("u" ::= V "s" + 184 ;;
   "u$b" ::= V "s$b" ;;
   "u$e" ::= V "s$e") ;;
  CALL "ring_ins" [V "m" + 0, V "m$b", V "m$e", V "u" + 0, V "u$b", V "u$e"] ;;
  ("$v" ::= BV.bor 32 (V "fl") 4 ;;
   "$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (("$a" ::= V "s" + 144 ;;
    ASSERT (V "s$b" <=? V "s" + 144 &&? V "s" + 144 + 4 <=? V "s$e") ;;
    "mtu" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "mtu" >=? 2147483648) ("mtu" ::= V "mtu" - 4294967296)) ;;
  ("$v" ::= BV.sub 64 (BV.add 64 160 (BV.cast 64 (V "mtu"))) 96 ;;
   "$a" ::= V "m" + 36 ;;
   ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("d" ::= V "m" + 96 ;;
   "d$b" ::= V "m$b" ;;
   "d$e" ::= V "m$e") ;;
  ("$v" ::= V "d" ;;
   "$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
   "mend"⟦V "$a"⟧ ::= V "d$e" ;;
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
   "$a" ::= V "m" + 56 ;;
   ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  ("$v" ::= V "z" ;;
   "$a" ::= V "m" + 16 ;;
   ASSERT (V "m$b" <=? V "m" + 16 &&? V "m" + 16 + 8 <=? V "m$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
   "mend"⟦V "$a"⟧ ::= V "z$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "z" ;;
   "$a" ::= V "m" + 24 ;;
   ASSERT (V "m$b" <=? V "m" + 24 &&? V "m" + 24 + 8 <=? V "m$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
   "mend"⟦V "$a"⟧ ::= V "z$e" ;;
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
   "$a" ::= V "m" + 72 ;;
   ASSERT (V "m$b" <=? V "m" + 72 &&? V "m" + 72 + 1 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 18446744073709551615 ;;
   "$a" ::= V "m" + 80 ;;
   ASSERT (V "m$b" <=? V "m" + 80 &&? V "m" + 80 + 8 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_pb_get" ::= V "m" + 0 ;;
   G "ret_pb_get$b" ::= V "m$b" ;;
   G "ret_pb_get$e" ::= V "m$e") ;;
  RET

def g_allocBody : Cmd :=
  WHEN (V "sz" ==? 0) (
    (G "ret_g_alloc" ::= 0 ;;
     G "ret_g_alloc$b" ::= 0 ;;
     G "ret_g_alloc$e" ::= 0) ;;
    RET) ;;
  CALL "malloc" [V "sz"] ;;
  ("r" ::= G "ret_malloc" + 0 ;;
   "r$b" ::= G "ret_malloc$b" ;;
   "r$e" ::= G "ret_malloc$e") ;;
  WHEN (V "r" ==? 0) STOP ;;
  (G "ret_g_alloc" ::= V "r" + 0 ;;
   G "ret_g_alloc$b" ::= V "r$b" ;;
   G "ret_g_alloc$e" ::= V "r$e") ;;
  RET

def ring_delBody : Cmd :=
  ("$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "e" + 8 ;;
   ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
   "y" ::= A "mem" (V "$a") ;;
   "y$b" ::= A "mbase" (V "$a") ;;
   "y$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "y" ;;
   "$a" ::= V "x" + 8 ;;
   ASSERT (V "x$b" <=? V "x" + 8 &&? V "x" + 8 + 8 <=? V "x$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "y$b" ;;
   "mend"⟦V "$a"⟧ ::= V "y$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "e" + 8 ;;
   ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
   "y" ::= A "mem" (V "$a") ;;
   "y$b" ::= A "mbase" (V "$a") ;;
   "y$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "y" ;;
   "$a" ::= V "x" + 0 ;;
   ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 8 <=? V "x$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "y$b" ;;
   "mend"⟦V "$a"⟧ ::= V "y$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  "$v" ::= V "z" ;;
  "$a" ::= V "e" + 8 ;;
  ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
  "mend"⟦V "$a"⟧ ::= V "z$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def ring_insBody : Cmd :=
  ("$a" ::= V "h" + 0 ;;
   ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 8 <=? V "h$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "x$b" ;;
   "mend"⟦V "$a"⟧ ::= V "x$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "e" ;;
   "$a" ::= V "h" + 0 ;;
   ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 8 <=? V "h$e") ;;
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
  ("$v" ::= V "h" ;;
   "$a" ::= V "e" + 8 ;;
   ASSERT (V "e$b" <=? V "e" + 8 &&? V "e" + 8 + 8 <=? V "e$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "h$b" ;;
   "mend"⟦V "$a"⟧ ::= V "h$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "e" + 0 ;;
   ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 8 <=? V "e$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  "$v" ::= V "e" ;;
  "$a" ::= V "x" + 8 ;;
  ASSERT (V "x$b" <=? V "x" + 8 &&? V "x" + 8 + 8 <=? V "x$e") ;;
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
  SKIP

def pb_putBody : Cmd :=
  WHEN (V "m" ==? 0) RET ;;
  ("$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (BV.band 32 (V "f") 4 !=? 0) (CALL "ring_del" [V "m" + 0, V "m$b", V "m$e"]) ;;
  ("$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (BV.band 32 (V "f") 1 !=? 0) (
    ("$a" ::= V "m" + 88 ;;
     ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
     "e" ::= A "mem" (V "$a") ;;
     "e$b" ::= A "mbase" (V "$a") ;;
     "e$e" ::= A "mend" (V "$a")) ;;
    CALL "free" [V "e" + 0, V "e$b", V "e$e"] ;;
    ("$a" ::= V "m" + 32 ;;
     ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= BV.band 32 (V "f") 4294967294 ;;
    "$a" ::= V "m" + 32 ;;
    ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  ("$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "f") 8 !=? 0) (
    ("$a" ::= V "m" + 64 ;;
     ASSERT (V "m$b" <=? V "m" + 64 &&? V "m" + 64 + 8 <=? V "m$e") ;;
     "c" ::= A "mem" (V "$a") ;;
     "c$b" ::= A "mbase" (V "$a") ;;
     "c$e" ::= A "mend" (V "$a")) ;;
    (("$a" ::= V "c" + 200 ;;
      ASSERT (V "c$b" <=? V "c" + 200 &&? V "c" + 200 + 4 <=? V "c$e") ;;
      "na" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "na" >=? 2147483648) ("na" ::= V "na" - 4294967296)) ;;
    ("$v" ::= V "na" - 1 ;;
     "$a" ::= V "c" + 200 ;;
     ASSERT (V "c$b" <=? V "c" + 200 &&? V "c" + 200 + 4 <=? V "c$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    CALL "free" [V "m" + 0, V "m$b", V "m$e"]) (
    ("$a" ::= V "m" + 32 ;;
     ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (BV.band 32 (V "f") 2 ==? 0) (
      ("$a" ::= V "m" + 64 ;;
       ASSERT (V "m$b" <=? V "m" + 64 &&? V "m" + 64 + 8 <=? V "m$e") ;;
       "c" ::= A "mem" (V "$a") ;;
       "c$b" ::= A "mbase" (V "$a") ;;
       "c$e" ::= A "mend" (V "$a")) ;;
      ("fq" ::= V "c" + 168 ;;
       "fq$b" ::= V "c$b" ;;
       "fq$e" ::= V "c$e") ;;
      CALL "ring_ins" [V "m" + 0, V "m$b", V "m$e", V "fq" + 0, V "fq$b", V "fq$e"] ;;
      "$v" ::= 2 ;;
      "$a" ::= V "m" + 32 ;;
      ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP))

def pb_joinBody : Cmd :=
  (("$a" ::= V "m" + 32 ;;
    ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
    "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (V "f") 1 !=? 0) (
     ("$a" ::= V "m" + 88 ;;
      ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
      "e" ::= A "mem" (V "$a") ;;
      "e$b" ::= A "mbase" (V "$a") ;;
      "e$e" ::= A "mend" (V "$a")) ;;
     (("$a" ::= V "m" + 36 ;;
       ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
       "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
     ("$a" ::= V "m" + 48 ;;
      ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     "room" ::= V "e" + V "sz" - V "d") (
     (("$a" ::= V "m" + 36 ;;
       ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
       "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
     ("$a" ::= V "m" + 48 ;;
      ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     "room" ::= V "m" + 96 + V "sz" - V "d")) ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
  (("$a" ::= V "n" + 56 ;;
    ASSERT (V "n$b" <=? V "n" + 56 &&? V "n" + 56 + 4 <=? V "n$e") ;;
    "nl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "nl" >=? 2147483648) ("nl" ::= V "nl" - 4294967296)) ;;
  WHEN (V "room" - V "ml" <? V "nl") (
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
    (("$a" ::= V "n" + 56 ;;
      ASSERT (V "n$b" <=? V "n" + 56 &&? V "n" + 56 + 4 <=? V "n$e") ;;
      "nl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "nl" >=? 2147483648) ("nl" ::= V "nl" - 4294967296)) ;;
    CALL "pb_grow" [V "m" + 0, V "m$b", V "m$e", V "ml" + V "nl"]) ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
  ("t" ::= V "d" + V "ml" ;;
   "t$b" ::= V "d$b" ;;
   "t$e" ::= V "d$e") ;;
  ("$a" ::= V "n" + 48 ;;
   ASSERT (V "n$b" <=? V "n" + 48 &&? V "n" + 48 + 8 <=? V "n$e") ;;
   "nd" ::= A "mem" (V "$a") ;;
   "nd$b" ::= A "mbase" (V "$a") ;;
   "nd$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "n" + 56 ;;
    ASSERT (V "n$b" <=? V "n" + 56 &&? V "n" + 56 + 4 <=? V "n$e") ;;
    "nl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "nl" >=? 2147483648) ("nl" ::= V "nl" - 4294967296)) ;;
  CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "nd" + 0, V "nd$b", V "nd$e", BV.cast 64 (V "nl")] ;;
  (("$a" ::= V "n" + 56 ;;
    ASSERT (V "n$b" <=? V "n" + 56 &&? V "n" + 56 + 4 <=? V "n$e") ;;
    "nl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "nl" >=? 2147483648) ("nl" ::= V "nl" - 4294967296)) ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
  ("$v" ::= V "ml" + V "nl" ;;
   "$a" ::= V "m" + 56 ;;
   ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  CALL "pb_put" [V "n" + 0, V "n$b", V "n$e"]

def pb_growBody : Cmd :=
  (("$a" ::= V "m" + 32 ;;
    ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
    "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (BV.band 32 (V "f") 1 !=? 0) (
     ("$a" ::= V "m" + 88 ;;
      ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
      "e" ::= A "mem" (V "$a") ;;
      "e$b" ::= A "mbase" (V "$a") ;;
      "e$e" ::= A "mend" (V "$a")) ;;
     (("$a" ::= V "m" + 36 ;;
       ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
       "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
     ("$a" ::= V "m" + 48 ;;
      ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     "room" ::= V "e" + V "sz" - V "d") (
     (("$a" ::= V "m" + 36 ;;
       ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
       "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
     ("$a" ::= V "m" + 48 ;;
      ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     "room" ::= V "m" + 96 + V "sz" - V "d")) ;;
  WHEN (V "size" <=? V "room") RET ;;
  ("$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "f") 1 !=? 0) (
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "m" + 88 ;;
     ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
     "e" ::= A "mem" (V "$a") ;;
     "e$b" ::= A "mbase" (V "$a") ;;
     "e$e" ::= A "mend" (V "$a")) ;;
    "gap" ::= V "d" - V "e" ;;
    ("$a" ::= V "m" + 88 ;;
     ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
     "e" ::= A "mem" (V "$a") ;;
     "e$b" ::= A "mbase" (V "$a") ;;
     "e$e" ::= A "mend" (V "$a")) ;;
    "k" ::= BV.cast 64 (V "size" + V "gap") ;;
    CALL "g_resize" [V "e" + 0, V "e$b", V "e$e", V "k"] ;;
    ("e" ::= G "ret_g_resize" + 0 ;;
     "e$b" ::= G "ret_g_resize$b" ;;
     "e$e" ::= G "ret_g_resize$e") ;;
    "$v" ::= V "e" ;;
    "$a" ::= V "m" + 88 ;;
    ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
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
    SKIP) (
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    "gap" ::= V "d" - (V "m" + 96) ;;
    "k" ::= BV.cast 64 (V "size" + V "gap") ;;
    CALL "g_alloc" [V "k"] ;;
    ("e" ::= G "ret_g_alloc" + 0 ;;
     "e$b" ::= G "ret_g_alloc$b" ;;
     "e$e" ::= G "ret_g_alloc$e") ;;
    ("$v" ::= V "e" ;;
     "$a" ::= V "m" + 88 ;;
     ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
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
    ("$a" ::= V "m" + 88 ;;
     ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
     "e" ::= A "mem" (V "$a") ;;
     "e$b" ::= A "mbase" (V "$a") ;;
     "e$e" ::= A "mend" (V "$a")) ;;
    ("t" ::= V "m" + 96 ;;
     "t$b" ::= V "m$b" ;;
     "t$e" ::= V "m$e") ;;
    (("$a" ::= V "m" + 36 ;;
      ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
      "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
    CALL "memcpy" [V "e" + 0, V "e$b", V "e$e", V "t" + 0, V "t$b", V "t$e", BV.cast 64 (V "sz")] ;;
    ("$a" ::= V "m" + 32 ;;
     ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "$v" ::= BV.bor 32 (V "f") 1 ;;
    "$a" ::= V "m" + 32 ;;
    ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  ("$a" ::= V "m" + 88 ;;
   ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
   "e" ::= A "mem" (V "$a") ;;
   "e$b" ::= A "mbase" (V "$a") ;;
   "e$e" ::= A "mend" (V "$a")) ;;
  ("d" ::= V "e" + V "gap" ;;
   "d$b" ::= V "e$b" ;;
   "d$e" ::= V "e$e") ;;
  ("$v" ::= V "d" ;;
   "$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
   "mend"⟦V "$a"⟧ ::= V "d$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  "$v" ::= V "size" + V "gap" ;;
  "$a" ::= V "m" + 36 ;;
  ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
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

def pb_trimBody : Cmd :=
  WHEN (V "m" ==? 0) RET ;;
  IF (V "len" >=? 0) (
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("d" ::= V "d" + V "len" ;;
     "d$b" ::= V "d$b" ;;
     "d$e" ::= V "d$e") ;;
    ("$v" ::= V "d" ;;
     "$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
     "mend"⟦V "$a"⟧ ::= V "d$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
    "$v" ::= V "l" - V "len" ;;
    "$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    "len" ::= -V "len" ;;
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
    "$v" ::= V "l" - V "len" ;;
    "$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP)

/-- Packet buffer operations (`pb_get`, `pb_put`, `pb_grow`, `pb_join`,
`pb_trim` of the library code) on four slots of a zeroed array. Each
input command picks an operation (`c % 6`) and slots (`(c >> 3) % 4`, `(c >>
5) % 4`): get into an empty slot, release, grow to `16 b`, join two slots,
trim by a signed byte (clamped to the length), or append the next `b % 32`
input bytes (no more than the free room). At most 24 commands; per command
the log `h_lg` holds the operation, the length, size and flags of the slot
and the count of allocated buffers. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_pb_get" : GVar), ("ret_pb_get$b" : GVar), ("ret_pb_get$e" : GVar), ("ret_g_alloc" : GVar), ("ret_g_alloc$b" : GVar), ("ret_g_alloc$e" : GVar), ("ret_ring_del" : GVar), ("ret_ring_ins" : GVar), ("ret_pb_put" : GVar), ("ret_pb_join" : GVar), ("ret_pb_grow" : GVar), ("ret_g_resize" : GVar), ("ret_g_resize$b" : GVar), ("ret_g_resize$e" : GVar), ("ret_pb_trim" : GVar), ("h_k" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar), ("h_sl" : GVar), ("h_sl$b" : GVar), ("h_sl$e" : GVar)]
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
    (("main", proc [] [("pos" : Var), ("k" : Var), ("go" : Var), ("c" : Var), ("op" : Var), ("i" : Var), ("j" : Var), ("b" : Var), ("a" : Var), ("l" : Var), ("w" : Var), ("fr" : Var), ("x" : Var), ("na" : Var), ("f" : Var), ("sz" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("sl" : Var), ("sl$b" : Var), ("sl$e" : Var), ("mi" : Var), ("mi$b" : Var), ("mi$e" : Var), ("mj" : Var), ("mj$b" : Var), ("mj$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("$a" : Var), ("$v" : Var)] mainBody) : PName × Proc),
    (("pb_get", proc ["s", "s$b", "s$e"] [("fl" : Var), ("mtu" : Var), ("na" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("f" : Var), ("f$b" : Var), ("f$e" : Var), ("u" : Var), ("u$b" : Var), ("u$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("$a" : Var), ("$v" : Var)] pb_getBody) : PName × Proc),
    (("g_alloc", proc ["sz"] ["r", "r$b", "r$e", "$a", "$v"] g_allocBody) : PName × Proc),
    (("ring_del", proc ["e", "e$b", "e$e"] ["x", "x$b", "x$e", "y", "y$b", "y$e", "z", "z$b", "z$e", "$a", "$v"] ring_delBody) : PName × Proc),
    (("ring_ins", proc ["e", "e$b", "e$e", "h", "h$b", "h$e"] ["x", "x$b", "x$e", "$a", "$v"] ring_insBody) : PName × Proc),
    (("pb_put", proc ["m", "m$b", "m$e"] ["f", "na", "e", "e$b", "e$e", "c", "c$b", "c$e", "fq", "fq$b", "fq$e", "$a", "$v"] pb_putBody) : PName × Proc),
    (("pb_join", proc ["m", "m$b", "m$e", "n", "n$b", "n$e"] [("f" : Var), ("sz" : Var), ("room" : Var), ("ml" : Var), ("nl" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("nd" : Var), ("nd$b" : Var), ("nd$e" : Var), ("$a" : Var), ("$v" : Var)] pb_joinBody) : PName × Proc),
    (("pb_grow", proc ["m", "m$b", "m$e", "size"] ["f", "sz", "room", "gap", "k", "e", "e$b", "e$e", "d", "d$b", "d$e", "t", "t$b", "t$e", "$a", "$v"] pb_growBody) : PName × Proc),
    (("g_resize", proc ["p", "p$b", "p$e", "sz"] ["r", "r$b", "r$e", "$a", "$v"] g_resizeBody) : PName × Proc),
    (("pb_trim", proc ["m", "m$b", "m$e", "len"] ["l", "d", "d$b", "d$e", "$a", "$v"] pb_trimBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T7684
