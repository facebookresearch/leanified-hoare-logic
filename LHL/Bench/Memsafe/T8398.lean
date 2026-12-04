/-
  memsafe benchmark `memsafe_8398`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8398Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8398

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
  CALL "calloc" [62, 8] ;;
  (G "h_lg" ::= G "ret_calloc" + 0 ;;
   G "h_lg$b" ::= G "ret_calloc$b" ;;
   G "h_lg$e" ::= G "ret_calloc$e") ;;
  "pos" ::= 0 ;;
  "k" ::= 0 ;;
  WHILE (V "pos" + 3 <=? G "$n" &&? V "k" <? 8) (
    ("$a" ::= G "$in" + V "pos" ;;
     ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (V "pos" + 1) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1) &&? G "$in" + (V "pos" + 1) + 1 <=? G "$in$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (V "pos" + 2) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 2) &&? G "$in" + (V "pos" + 2) + 1 <=? G "$in$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    "len" ::= V "a" * 256 + V "b" ;;
    WHEN (G "$n" - V "pos" - 3 <? V "len") ("len" ::= G "$n" - V "pos" - 3) ;;
    WHEN (V "len" >? 1500) ("len" ::= 1500) ;;
    CALL "pb_get" [V "s" + 0, V "s$b", V "s$e"] ;;
    ("m" ::= G "ret_pb_get" + 0 ;;
     "m$b" ::= G "ret_pb_get$b" ;;
     "m$e" ::= G "ret_pb_get$e") ;;
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("d" ::= V "d" + 64 ;;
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
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("y" ::= G "$in" + (V "pos" + 3) ;;
     "y$b" ::= G "$in$b" ;;
     "y$e" ::= G "$in$e") ;;
    CALL "memcpy" [V "d" + 0, V "d$b", V "d$e", V "y" + 0, V "y$b", V "y$e", V "len"] ;;
    ("$v" ::= V "len" ;;
     "$a" ::= V "m" + 56 ;;
     ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    WHEN (V "f" % 2 ==? 1 &&? V "len" >=? 20) (
      ("$a" ::= V "m" + 48 ;;
       ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
       "d" ::= A "mem" (V "$a") ;;
       "d$b" ::= A "mbase" (V "$a") ;;
       "d$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "d" + 0 ;;
       ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      "hl" ::= V "a" % 16 * 4 ;;
      WHEN (V "hl" >=? 20 &&? V "hl" <=? V "len") (
        "sum" ::= 0 ;;
        ("$v" ::= 0 ;;
         "$a" ::= V "d" + 10 ;;
         ASSERT (V "d$b" <=? V "d" + 10 &&? V "d" + 10 + 1 <=? V "d$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 0 ;;
         "$a" ::= V "d" + 11 ;;
         ASSERT (V "d$b" <=? V "d" + 11 &&? V "d" + 11 + 1 <=? V "d$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "i" ::= 0 ;;
        WHILE (V "i" <? V "hl") (
          ("$a" ::= V "d" + V "i" ;;
           ASSERT (V "d$b" <=? V "d" + V "i" &&? V "d" + V "i" + 1 <=? V "d$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "d" + (V "i" + 1) ;;
           ASSERT (V "d$b" <=? V "d" + (V "i" + 1) &&? V "d" + (V "i" + 1) + 1 <=? V "d$e") ;;
           "b" ::= A "mem" (V "$a") + 256 * 0) ;;
          "sum" ::= V "sum" + V "a" + 256 * V "b" ;;
          "i" ::= V "i" + 2) ;;
        "sum" ::= V "sum" / 65536 + V "sum" % 65536 ;;
        "sum" ::= V "sum" / 65536 + V "sum" % 65536 ;;
        "sum" ::= 65535 - V "sum" ;;
        ("$v" ::= V "sum" % 256 ;;
         "$a" ::= V "d" + 10 ;;
         ASSERT (V "d$b" <=? V "d" + 10 &&? V "d" + 10 + 1 <=? V "d$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "$v" ::= V "sum" / 256 ;;
        "$a" ::= V "d" + 11 ;;
        ASSERT (V "d$b" <=? V "d" + 11 &&? V "d" + 11 + 1 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) ;;
    CALL "net_input" [V "m" + 0, V "m$b", V "m$e"] ;;
    ("$a" ::= G "$in" + (V "pos" + 1) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1) &&? G "$in" + (V "pos" + 1) + 1 <=? G "$in$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (V "pos" + 2) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 2) &&? G "$in" + (V "pos" + 2) + 1 <=? G "$in$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    "pos" ::= V "pos" + 3 + V "a" * 256 + V "b" ;;
    "k" ::= V "k" + 1) ;;
  "q" ::= 0 ;;
  ("$a" ::= V "s" + 248 ;;
   ASSERT (V "s$b" <=? V "s" + 248 &&? V "s" + 248 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") ;;
   "l$b" ::= A "mbase" (V "$a") ;;
   "l$e" ::= A "mend" (V "$a")) ;;
  WHILE (V "l" !=? V "s" + 248) (
    "q" ::= V "q" + 1 ;;
    "$a" ::= V "l" + 0 ;;
    ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
    "l" ::= A "mem" (V "$a") ;;
    "l$b" ::= A "mbase" (V "$a") ;;
    "l$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "q" ;;
   "$a" ::= G "h_lg" + 480 ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 480 &&? G "h_lg" + 480 + 8 <=? G "h_lg$e") ;;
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
    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "a" >=? 2147483648) ("a" ::= V "a" - 4294967296)) ;;
  "$v" ::= V "a" ;;
  "$a" ::= G "h_lg" + 488 ;;
  ASSERT (G "h_lg$b" <=? G "h_lg" + 488 &&? G "h_lg" + 488 + 8 <=? G "h_lg$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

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

def net_inputBody : Cmd :=
  ("$a" ::= V "m" + 64 ;;
   ASSERT (V "m$b" <=? V "m" + 64 &&? V "m" + 64 + 8 <=? V "m$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  "go" ::= 1 ;;
  ("$a" ::= V "s" + 13 ;;
   ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) ("go" ::= 0) ;;
  WHEN (V "go" ==? 1) (
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
    WHEN (BV.cast 64 (V "ml") <? 20) ("go" ::= 0)) ;;
  WHEN (V "go" ==? 1) (
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "ip" ::= A "mem" (V "$a") ;;
     "ip$b" ::= A "mbase" (V "$a") ;;
     "ip$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "ip" + 0 ;;
     ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.lshr 8 (V "x") 4 !=? 4) ("go" ::= 0)) ;;
  WHEN (V "go" ==? 1) (
    ("$a" ::= V "ip" + 0 ;;
     ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "hb" ::= BV.band 32 (V "x") 15 * 4 ;;
    IF (V "hb" <? 20) (
      "go" ::= 0) (
      (("$a" ::= V "m" + 56 ;;
        ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
        "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
      WHEN (V "ml" <? V "hb") ("go" ::= 0))) ;;
  WHEN (V "go" ==? 1) (
    CALL "sum16" [V "m" + 0, V "m$b", V "m$e", V "hb"] ;;
    WHEN (G "ret_sum16" !=? 0) ("go" ::= 0)) ;;
  WHEN (V "go" ==? 1) (
    ("$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (BV.band 16 (V "x") 65280) 8) ;;
     "$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "x" <? V "hb") ("go" ::= 0)) ;;
  WHEN (V "go" ==? 1) (
    ("$a" ::= V "ip" + 4 ;;
     ASSERT (V "ip$b" <=? V "ip" + 4 &&? V "ip" + 4 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (BV.band 16 (V "x") 65280) 8) ;;
     "$a" ::= V "ip" + 4 ;;
     ASSERT (V "ip$b" <=? V "ip" + 4 &&? V "ip" + 4 + 2 <=? V "ip$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$a" ::= V "ip" + 6 ;;
     ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (BV.band 16 (V "x") 65280) 8) ;;
     "$a" ::= V "ip" + 6 ;;
     ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
    ("$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "ml" <? V "x") ("go" ::= 0)) ;;
  WHEN (V "go" ==? 1) (
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
    ("$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "x" <? V "ml") (
      ("$a" ::= V "ip" + 2 ;;
       ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      (("$a" ::= V "m" + 56 ;;
        ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
        "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
      CALL "pb_trim" [V "m" + 0, V "m$b", V "m$e", V "x" - V "ml"]) ;;
    ("$a" ::= V "ip" + 8 ;;
     ASSERT (V "ip$b" <=? V "ip" + 8 &&? V "ip" + 8 + 1 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "x" ==? 0) (
      CALL "err_report" [V "m" + 0, V "m$b", V "m$e", 11, 0, 0] ;;
      "go" ::= 0)) ;;
  WHEN (V "go" ==? 0) (
    CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"] ;;
    RET) ;;
  ("$a" ::= V "ip" + 6 ;;
   ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (BV.band 32 (V "x") (BV.compl 32 16384) !=? 0) (
    ("$a" ::= V "s" + 248 ;;
     ASSERT (V "s$b" <=? V "s" + 248 &&? V "s" + 248 + 8 <=? V "s$e") ;;
     "l" ::= A "mem" (V "$a") ;;
     "l$b" ::= A "mbase" (V "$a") ;;
     "l$e" ::= A "mend" (V "$a")) ;;
    "found" ::= 0 ;;
    WHILE (V "found" ==? 0 &&? V "l" !=? V "s" + 248) (
      ("q" ::= V "l" + 0 ;;
       "q$b" ::= V "l$b" ;;
       "q$e" ::= V "l$e") ;;
      ("$a" ::= V "ip" + 4 ;;
       ASSERT (V "ip$b" <=? V "ip" + 4 &&? V "ip" + 4 + 2 <=? V "ip$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "q" + 18 ;;
       ASSERT (V "q$b" <=? V "q" + 18 &&? V "q" + 18 + 2 <=? V "q$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "x" ==? V "y") (
        ("$a" ::= V "ip" + 12 ;;
         ASSERT (V "ip$b" <=? V "ip" + 12 &&? V "ip" + 12 + 4 <=? V "ip$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$a" ::= V "q" + 20 ;;
         ASSERT (V "q$b" <=? V "q" + 20 &&? V "q" + 20 + 4 <=? V "q$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "x" ==? V "y") (
          ("$a" ::= V "ip" + 16 ;;
           ASSERT (V "ip$b" <=? V "ip" + 16 &&? V "ip" + 16 + 4 <=? V "ip$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          ("$a" ::= V "q" + 24 ;;
           ASSERT (V "q$b" <=? V "q" + 24 &&? V "q" + 24 + 4 <=? V "q$e") ;;
           "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHEN (V "x" ==? V "y") (
            ("$a" ::= V "ip" + 9 ;;
             ASSERT (V "ip$b" <=? V "ip" + 9 &&? V "ip" + 9 + 1 <=? V "ip$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$a" ::= V "q" + 17 ;;
             ASSERT (V "q$b" <=? V "q" + 17 &&? V "q" + 17 + 1 <=? V "q$e") ;;
             "y" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "x" ==? V "y") ("found" ::= 1)))) ;;
      WHEN (V "found" ==? 0) (
        "$a" ::= V "l" + 0 ;;
        ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
        "l" ::= A "mem" (V "$a") ;;
        "l$b" ::= A "mbase" (V "$a") ;;
        "l$e" ::= A "mend" (V "$a"))) ;;
    WHEN (V "found" ==? 0) (
      "q" ::= 0 ;;
      "q$b" ::= 0 ;;
      "q$e" ::= 0) ;;
    ("$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= V "x" - V "hb" ;;
     "$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$a" ::= V "ip" + 6 ;;
     ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 32 (V "x") 8192 !=? 0) (
      ("$a" ::= V "ip" + 1 ;;
       ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * 0) ;;
      "$v" ::= BV.bor 8 (V "y") 1 ;;
      "$a" ::= V "ip" + 1 ;;
      ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      ("$a" ::= V "ip" + 1 ;;
       ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * 0) ;;
      "$v" ::= BV.band 8 (V "y") 254 ;;
      "$a" ::= V "ip" + 1 ;;
      ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    ("$a" ::= V "ip" + 6 ;;
     ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= BV.shl 32 (V "x") 3 ;;
     "$a" ::= V "ip" + 6 ;;
     ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$a" ::= V "ip" + 1 ;;
     ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    "x" ::= 1 ;;
    WHEN (BV.band 8 (V "y") 1 ==? 0) (
      "$a" ::= V "ip" + 6 ;;
      ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (V "x" !=? 0) (
      CALL "reassemble" [V "s" + 0, V "s$b", V "s$e", V "ip" + 0, V "ip$b", V "ip$e", V "q" + 0, V "q$b", V "q$e"] ;;
      ("ip" ::= G "ret_reassemble" + 0 ;;
       "ip$b" ::= G "ret_reassemble$b" ;;
       "ip$e" ::= G "ret_reassemble$e") ;;
      WHEN (V "ip" ==? 0) RET ;;
      CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "ip" + 0, V "ip$b", V "ip$e"] ;;
      "m" ::= G "ret_pb_owner" + 0 ;;
      "m$b" ::= G "ret_pb_owner$b" ;;
      "m$e" ::= G "ret_pb_owner$e") (
      WHEN (V "q" !=? 0) (
        CALL "chain_drop" [V "s" + 0, V "s$b", V "s$e", V "q" + 0, V "q$b", V "q$e"]))) (
    ("$a" ::= V "ip" + 2 ;;
     ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "$v" ::= V "x" - V "hb" ;;
    "$a" ::= V "ip" + 2 ;;
    ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
  ("$a" ::= V "ip" + 9 ;;
   ASSERT (V "ip$b" <=? V "ip" + 9 &&? V "ip" + 9 + 1 <=? V "ip$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "x" ==? 6) (
    CALL "deliver_6" [V "m" + 0, V "m$b", V "m$e", V "hb"]) (
    IF (V "x" ==? 17) (
      CALL "deliver_17" [V "m" + 0, V "m$b", V "m$e", V "hb"]) (
      IF (V "x" ==? 1) (
        CALL "deliver_1" [V "m" + 0, V "m$b", V "m$e", V "hb"]) (
        CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"])))

def sum16Body : Cmd :=
  "odd" ::= 0 ;;
  "sum" ::= 0 ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
  "rem" ::= BV.cast 64 (V "ml") ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "data" ::= A "mem" (V "$a") ;;
   "data$b" ::= A "mbase" (V "$a") ;;
   "data$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "rem" ==? 0) (
    G "ret_sum16" ::= 65535 ;;
    RET) ;;
  WHEN (V "len" <? V "rem") ("rem" ::= V "len") ;;
  "acc" ::= 0 ;;
  WHEN (BV.band 64 (V "data") 1 !=? 0) (
    "odd" ::= 1 ;;
    ("$a" ::= V "data" + 0 ;;
     ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 1 <=? V "data$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "acc" ::= BV.shl 64 (V "x") 8 ;;
    ("data" ::= V "data" + 1 ;;
     "data$b" ::= V "data$b" ;;
     "data$e" ::= V "data$e") ;;
    "rem" ::= BV.sub 64 (V "rem") 1) ;;
  "swap" ::= V "odd" ;;
  "go" ::= 1 ;;
  WHEN (BV.band 64 (V "data") 2 !=? 0) (
    IF (V "rem" <? 2) (
      "go" ::= 0) (
      ("$a" ::= V "data" + 0 ;;
       ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 2 <=? V "data$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "acc" ::= BV.add 64 (V "acc") (V "x") ;;
      ("data" ::= V "data" + 2 ;;
       "data$b" ::= V "data$b" ;;
       "data$e" ::= V "data$e") ;;
      "rem" ::= BV.sub 64 (V "rem") 2)) ;;
  WHEN (V "go" ==? 1) (
    WHILE (V "rem" >=? 64) (
      ((("$a" ::= V "data" + 0 ;;
         ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 4 ;;
         ASSERT (V "data$b" <=? V "data" + 4 &&? V "data" + 4 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 8 ;;
         ASSERT (V "data$b" <=? V "data" + 8 &&? V "data" + 8 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 12 ;;
         ASSERT (V "data$b" <=? V "data" + 12 &&? V "data" + 12 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 16 ;;
         ASSERT (V "data$b" <=? V "data" + 16 &&? V "data" + 16 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 20 ;;
         ASSERT (V "data$b" <=? V "data" + 20 &&? V "data" + 20 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 24 ;;
         ASSERT (V "data$b" <=? V "data" + 24 &&? V "data" + 24 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 28 ;;
         ASSERT (V "data$b" <=? V "data" + 28 &&? V "data" + 28 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 32 ;;
         ASSERT (V "data$b" <=? V "data" + 32 &&? V "data" + 32 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 36 ;;
         ASSERT (V "data$b" <=? V "data" + 36 &&? V "data" + 36 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 40 ;;
         ASSERT (V "data$b" <=? V "data" + 40 &&? V "data" + 40 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 44 ;;
         ASSERT (V "data$b" <=? V "data" + 44 &&? V "data" + 44 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 48 ;;
         ASSERT (V "data$b" <=? V "data" + 48 &&? V "data" + 48 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 52 ;;
         ASSERT (V "data$b" <=? V "data" + 52 &&? V "data" + 52 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 56 ;;
         ASSERT (V "data$b" <=? V "data" + 56 &&? V "data" + 56 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        ("$a" ::= V "data" + 60 ;;
         ASSERT (V "data$b" <=? V "data" + 60 &&? V "data" + 60 + 4 <=? V "data$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc" ::= BV.add 64 (V "acc") (V "x") ;;
        SKIP) ;;
       "data" ::= V "data" + 64 ;;
       "data$b" ::= V "data$b" ;;
       "data$e" ::= V "data$e") ;;
      "rem" ::= BV.sub 64 (V "rem") 64 ;;
      WHEN (BV.band 64 (V "acc") 13835058055282163712 !=? 0) (
        WHEN (V "swap" !=? 0) (
          "acc" ::= BV.add 64 (BV.shl 64 (V "acc") 8) (BV.lshr 64 (V "acc") 56)) ;;
        "sum" ::= BV.add 64 (V "sum") (BV.lshr 64 (V "acc") 32) ;;
        "sum" ::= BV.add 64 (V "sum") (BV.band 64 (V "acc") 4294967295) ;;
        "acc" ::= 0)) ;;
    WHEN (BV.band 64 (V "rem") 32 !=? 0) (
      (("$a" ::= V "data" + 0 ;;
        ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 4 ;;
        ASSERT (V "data$b" <=? V "data" + 4 &&? V "data" + 4 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 8 ;;
        ASSERT (V "data$b" <=? V "data" + 8 &&? V "data" + 8 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 12 ;;
        ASSERT (V "data$b" <=? V "data" + 12 &&? V "data" + 12 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 16 ;;
        ASSERT (V "data$b" <=? V "data" + 16 &&? V "data" + 16 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 20 ;;
        ASSERT (V "data$b" <=? V "data" + 20 &&? V "data" + 20 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 24 ;;
        ASSERT (V "data$b" <=? V "data" + 24 &&? V "data" + 24 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 28 ;;
        ASSERT (V "data$b" <=? V "data" + 28 &&? V "data" + 28 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       SKIP) ;;
      "data" ::= V "data" + 32 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e") ;;
    WHEN (BV.band 64 (V "rem") 16 !=? 0) (
      (("$a" ::= V "data" + 0 ;;
        ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 4 ;;
        ASSERT (V "data$b" <=? V "data" + 4 &&? V "data" + 4 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 8 ;;
        ASSERT (V "data$b" <=? V "data" + 8 &&? V "data" + 8 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 12 ;;
        ASSERT (V "data$b" <=? V "data" + 12 &&? V "data" + 12 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       SKIP) ;;
      "data" ::= V "data" + 16 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e") ;;
    WHEN (BV.band 64 (V "rem") 8 !=? 0) (
      (("$a" ::= V "data" + 0 ;;
        ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       ("$a" ::= V "data" + 4 ;;
        ASSERT (V "data$b" <=? V "data" + 4 &&? V "data" + 4 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       SKIP) ;;
      "data" ::= V "data" + 8 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e") ;;
    WHEN (BV.band 64 (V "rem") 4 !=? 0) (
      (("$a" ::= V "data" + 0 ;;
        ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 4 <=? V "data$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       "acc" ::= BV.add 64 (V "acc") (V "x") ;;
       SKIP) ;;
      "data" ::= V "data" + 4 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e") ;;
    WHEN (BV.band 64 (V "rem") 2 !=? 0) (
      ("$a" ::= V "data" + 0 ;;
       ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 2 <=? V "data$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "acc" ::= BV.add 64 (V "acc") (V "x") ;;
      "data" ::= V "data" + 2 ;;
      "data$b" ::= V "data$b" ;;
      "data$e" ::= V "data$e")) ;;
  WHEN (BV.band 64 (V "rem") 1 !=? 0) (
    ("$a" ::= V "data" + 0 ;;
     ASSERT (V "data$b" <=? V "data" + 0 &&? V "data" + 0 + 1 <=? V "data$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "acc" ::= BV.add 64 (V "acc") (V "x") ;;
    "odd" ::= 1 - V "odd") ;;
  WHEN (V "swap" !=? 0) (
    "acc" ::= BV.add 64 (BV.shl 64 (V "acc") 8) (BV.lshr 64 (V "acc") 56)) ;;
  "sum" ::= BV.add 64 (V "sum") (BV.add 64 (BV.lshr 64 (V "acc") 32) (BV.band 64 (V "acc") 4294967295)) ;;
  "sum" ::= BV.add 64 (BV.lshr 64 (V "sum") 32) (BV.band 64 (V "sum") 4294967295) ;;
  "fa" ::= BV.cast 32 (BV.add 64 (BV.add 64 (BV.lshr 64 (V "sum") 48) (BV.band 64 (BV.lshr 64 (V "sum") 32) 65535)) (BV.add 64 (BV.band 64 (BV.lshr 64 (V "sum") 16) 65535) (BV.band 64 (V "sum") 65535))) ;;
  "fa" ::= BV.add 32 (BV.lshr 32 (V "fa") 16) (BV.band 32 (V "fa") 65535) ;;
  "fa" ::= BV.add 32 (BV.lshr 32 (V "fa") 16) (BV.band 32 (V "fa") 65535) ;;
  G "ret_sum16" ::= BV.cast 16 (BV.compl 32 (V "fa")) ;;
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

def err_reportBody : Cmd :=
  CALL "put_rec" [100, V "ty", V "cd", V "mn", 0]

def put_recBody : Cmd :=
  WHEN (G "h_nlog" >=? 12) RET ;;
  ("$v" ::= V "a" ;;
   "$a" ::= G "h_lg" + 40 * G "h_nlog" ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + 40 * G "h_nlog" &&? G "h_lg" + 40 * G "h_nlog" + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "b" ;;
   "$a" ::= G "h_lg" + (40 * G "h_nlog" + 8) ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * G "h_nlog" + 8) &&? G "h_lg" + (40 * G "h_nlog" + 8) + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= G "h_lg" + (40 * G "h_nlog" + 16) ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * G "h_nlog" + 16) &&? G "h_lg" + (40 * G "h_nlog" + 16) + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "d" ;;
   "$a" ::= G "h_lg" + (40 * G "h_nlog" + 24) ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * G "h_nlog" + 24) &&? G "h_lg" + (40 * G "h_nlog" + 24) + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "e" ;;
   "$a" ::= G "h_lg" + (40 * G "h_nlog" + 32) ;;
   ASSERT (G "h_lg$b" <=? G "h_lg" + (40 * G "h_nlog" + 32) &&? G "h_lg" + (40 * G "h_nlog" + 32) + 8 <=? G "h_lg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "h_nlog" ::= G "h_nlog" + 1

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

def reassembleBody : Cmd :=
  CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "ip" + 0, V "ip$b", V "ip$e"] ;;
  ("m" ::= G "ret_pb_owner" + 0 ;;
   "m$b" ::= G "ret_pb_owner$b" ;;
   "m$e" ::= G "ret_pb_owner$e") ;;
  ("first" ::= V "q" + -16 ;;
   "first$b" ::= V "q$b" ;;
   "first$e" ::= V "q$e") ;;
  ("$a" ::= V "ip" + 0 ;;
   ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  "hb" ::= BV.band 32 (V "x") 15 * 4 ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("d" ::= V "d" + V "hb" ;;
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
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
  ("$v" ::= V "x" - V "hb" ;;
   "$a" ::= V "m" + 56 ;;
   ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "go" ::= 1 ;;
  WHEN (V "q" ==? 0) (
    CALL "pb_get" [V "s" + 0, V "s$b", V "s$e"] ;;
    ("t" ::= G "ret_pb_get" + 0 ;;
     "t$b" ::= G "ret_pb_get$b" ;;
     "t$e" ::= G "ret_pb_get$e") ;;
    IF (V "t" ==? 0) (
      "go" ::= 0) (
      ("$a" ::= V "t" + 48 ;;
       ASSERT (V "t$b" <=? V "t" + 48 &&? V "t" + 48 + 8 <=? V "t$e") ;;
       "first" ::= A "mem" (V "$a") ;;
       "first$b" ::= A "mbase" (V "$a") ;;
       "first$e" ::= A "mend" (V "$a")) ;;
      ("q" ::= V "first" + 16 ;;
       "q$b" ::= V "first$b" ;;
       "q$e" ::= V "first$e") ;;
      ("h" ::= V "s" + 248 ;;
       "h$b" ::= V "s$b" ;;
       "h$e" ::= V "s$e") ;;
      CALL "ring_ins" [V "q" + 0, V "q$b", V "q$e", V "h" + 0, V "h$b", V "h$e"] ;;
      ("$v" ::= 60 ;;
       "$a" ::= V "q" + 16 ;;
       ASSERT (V "q$b" <=? V "q" + 16 &&? V "q" + 16 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= V "ip" + 9 ;;
       ASSERT (V "ip$b" <=? V "ip" + 9 &&? V "ip" + 9 + 1 <=? V "ip$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "q" + 17 ;;
       ASSERT (V "q$b" <=? V "q" + 17 &&? V "q" + 17 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= V "ip" + 4 ;;
       ASSERT (V "ip$b" <=? V "ip" + 4 &&? V "ip" + 4 + 2 <=? V "ip$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "q" + 18 ;;
       ASSERT (V "q$b" <=? V "q" + 18 &&? V "q" + 18 + 2 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("$v" ::= V "first" ;;
       "$a" ::= V "first" + 8 ;;
       ASSERT (V "first$b" <=? V "first" + 8 &&? V "first" + 8 + 8 <=? V "first$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "first$b" ;;
       "mend"⟦V "$a"⟧ ::= V "first$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$v" ::= V "first" ;;
       "$a" ::= V "first" + 0 ;;
       ASSERT (V "first$b" <=? V "first" + 0 &&? V "first" + 0 + 8 <=? V "first$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "first$b" ;;
       "mend"⟦V "$a"⟧ ::= V "first$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$a" ::= V "ip" + 12 ;;
       ASSERT (V "ip$b" <=? V "ip" + 12 &&? V "ip" + 12 + 4 <=? V "ip$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "q" + 20 ;;
       ASSERT (V "q$b" <=? V "q" + 20 &&? V "q" + 20 + 4 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$a" ::= V "ip" + 16 ;;
       ASSERT (V "ip$b" <=? V "ip" + 16 &&? V "ip" + 16 + 4 <=? V "ip$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "q" + 24 ;;
       ASSERT (V "q$b" <=? V "q" + 24 &&? V "q" + 24 + 4 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("cur" ::= V "first" + 0 ;;
       "cur$b" ::= V "first$b" ;;
       "cur$e" ::= V "first$e") ;;
      "go" ::= 2)) ;;
  WHEN (V "go" ==? 1) (
    ("$a" ::= V "first" + 0 ;;
     ASSERT (V "first$b" <=? V "first" + 0 &&? V "first" + 0 + 8 <=? V "first$e") ;;
     "cur" ::= A "mem" (V "$a") ;;
     "cur$b" ::= A "mbase" (V "$a") ;;
     "cur$e" ::= A "mend" (V "$a")) ;;
    "z" ::= 1 ;;
    WHILE (V "z" ==? 1 &&? V "cur" !=? V "first") (
      ("$a" ::= V "cur" + 22 ;;
       ASSERT (V "cur$b" <=? V "cur" + 22 &&? V "cur" + 22 + 2 <=? V "cur$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "ip" + 6 ;;
       ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (V "y" <? V "x") (
        "z" ::= 0) (
        "$a" ::= V "cur" + 0 ;;
        ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
        "cur" ::= A "mem" (V "$a") ;;
        "cur$b" ::= A "mbase" (V "$a") ;;
        "cur$e" ::= A "mend" (V "$a"))) ;;
    ("$a" ::= V "cur" + 8 ;;
     ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
     "pv" ::= A "mem" (V "$a") ;;
     "pv$b" ::= A "mbase" (V "$a") ;;
     "pv$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "pv" !=? V "first") (
      ("$a" ::= V "cur" + 8 ;;
       ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
       "pq" ::= A "mem" (V "$a") ;;
       "pq$b" ::= A "mbase" (V "$a") ;;
       "pq$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "pq" + 22 ;;
       ASSERT (V "pq$b" <=? V "pq" + 22 &&? V "pq" + 22 + 2 <=? V "pq$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "pq" + 18 ;;
       ASSERT (V "pq$b" <=? V "pq" + 18 &&? V "pq" + 18 + 2 <=? V "pq$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "ip" + 6 ;;
       ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
       "z" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "i" ::= V "x" + V "y" - V "z" ;;
      WHEN (V "i" >? 0) (
        ("$a" ::= V "ip" + 2 ;;
         ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        IF (V "x" <=? V "i") (
          "go" ::= 0) (
          CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "ip" + 0, V "ip$b", V "ip$e"] ;;
          ("e" ::= G "ret_pb_owner" + 0 ;;
           "e$b" ::= G "ret_pb_owner$b" ;;
           "e$e" ::= G "ret_pb_owner$e") ;;
          CALL "pb_trim" [V "e" + 0, V "e$b", V "e$e", V "i"] ;;
          ("$a" ::= V "ip" + 6 ;;
           ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$v" ::= V "x" + V "i" ;;
           "$a" ::= V "ip" + 6 ;;
           ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           SKIP) ;;
          ("$a" ::= V "ip" + 2 ;;
           ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          "$v" ::= V "x" - V "i" ;;
          "$a" ::= V "ip" + 2 ;;
          ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          SKIP))) ;;
    WHEN (V "go" ==? 1) (
      "z" ::= 1 ;;
      WHILE (V "z" ==? 1 &&? V "cur" !=? V "first") (
        ("$a" ::= V "ip" + 6 ;;
         ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= V "ip" + 2 ;;
         ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= V "cur" + 22 ;;
         ASSERT (V "cur$b" <=? V "cur" + 22 &&? V "cur" + 22 + 2 <=? V "cur$e") ;;
         "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        IF (V "dl" <? V "x" + V "y") (
          ("$a" ::= V "ip" + 6 ;;
           ASSERT (V "ip$b" <=? V "ip" + 6 &&? V "ip" + 6 + 2 <=? V "ip$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$a" ::= V "ip" + 2 ;;
           ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
           "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$a" ::= V "cur" + 22 ;;
           ASSERT (V "cur$b" <=? V "cur" + 22 &&? V "cur" + 22 + 2 <=? V "cur$e") ;;
           "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          "i" ::= V "x" + V "y" - V "dl" ;;
          ("$a" ::= V "cur" + 18 ;;
           ASSERT (V "cur$b" <=? V "cur" + 18 &&? V "cur" + 18 + 2 <=? V "cur$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          IF (V "i" <? V "x") (
            ("$a" ::= V "cur" + 18 ;;
             ASSERT (V "cur$b" <=? V "cur" + 18 &&? V "cur" + 18 + 2 <=? V "cur$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= V "x" - V "i" ;;
             "$a" ::= V "cur" + 18 ;;
             ASSERT (V "cur$b" <=? V "cur" + 18 &&? V "cur" + 18 + 2 <=? V "cur$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             SKIP) ;;
            ("$a" ::= V "cur" + 22 ;;
             ASSERT (V "cur$b" <=? V "cur" + 22 &&? V "cur" + 22 + 2 <=? V "cur$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= V "x" + V "i" ;;
             "$a" ::= V "cur" + 22 ;;
             ASSERT (V "cur$b" <=? V "cur" + 22 &&? V "cur" + 22 + 2 <=? V "cur$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             SKIP) ;;
            CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "cur" + 0, V "cur$b", V "cur$e"] ;;
            ("e" ::= G "ret_pb_owner" + 0 ;;
             "e$b" ::= G "ret_pb_owner$b" ;;
             "e$e" ::= G "ret_pb_owner$e") ;;
            CALL "pb_trim" [V "e" + 0, V "e$b", V "e$e", V "i"] ;;
            "z" ::= 0) (
            ("pv" ::= V "cur" + 0 ;;
             "pv$b" ::= V "cur$b" ;;
             "pv$e" ::= V "cur$e") ;;
            ("$a" ::= V "cur" + 0 ;;
             ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
             "cur" ::= A "mem" (V "$a") ;;
             "cur$b" ::= A "mbase" (V "$a") ;;
             "cur$e" ::= A "mend" (V "$a")) ;;
            CALL "chain_del" [V "pv" + 0, V "pv$b", V "pv$e"] ;;
            CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "pv" + 0, V "pv$b", V "pv$e"] ;;
            ("e" ::= G "ret_pb_owner" + 0 ;;
             "e$b" ::= G "ret_pb_owner$b" ;;
             "e$e" ::= G "ret_pb_owner$e") ;;
            CALL "pb_put" [V "e" + 0, V "e$b", V "e$e"])) (
          "z" ::= 0)) ;;
      "go" ::= 2)) ;;
  WHEN (V "go" ==? 0) (
    CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"] ;;
    (G "ret_reassemble" ::= 0 ;;
     G "ret_reassemble$b" ::= 0 ;;
     G "ret_reassemble$e" ::= 0) ;;
    RET) ;;
  ("t" ::= V "ip" + -16 ;;
   "t$b" ::= V "ip$b" ;;
   "t$e" ::= V "ip$e") ;;
  ("$a" ::= V "cur" + 8 ;;
   ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
   "pv" ::= A "mem" (V "$a") ;;
   "pv$b" ::= A "mbase" (V "$a") ;;
   "pv$e" ::= A "mend" (V "$a")) ;;
  CALL "chain_ins" [V "t" + 0, V "t$b", V "t$e", V "pv" + 0, V "pv$b", V "pv$e"] ;;
  "nxt" ::= 0 ;;
  ("$a" ::= V "first" + 0 ;;
   ASSERT (V "first$b" <=? V "first" + 0 &&? V "first" + 0 + 8 <=? V "first$e") ;;
   "cur" ::= A "mem" (V "$a") ;;
   "cur$b" ::= A "mbase" (V "$a") ;;
   "cur$e" ::= A "mend" (V "$a")) ;;
  WHILE (V "cur" !=? V "first") (
    ("$a" ::= V "cur" + 22 ;;
     ASSERT (V "cur$b" <=? V "cur" + 22 &&? V "cur" + 22 + 2 <=? V "cur$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "x" !=? V "nxt") (
      (G "ret_reassemble" ::= 0 ;;
       G "ret_reassemble$b" ::= 0 ;;
       G "ret_reassemble$e" ::= 0) ;;
      RET) ;;
    ("$a" ::= V "cur" + 18 ;;
     ASSERT (V "cur$b" <=? V "cur" + 18 &&? V "cur" + 18 + 2 <=? V "cur$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "nxt" ::= V "nxt" + V "x" ;;
    "$a" ::= V "cur" + 0 ;;
    ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
    "cur" ::= A "mem" (V "$a") ;;
    "cur$b" ::= A "mbase" (V "$a") ;;
    "cur$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "cur" + 8 ;;
   ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
   "pv" ::= A "mem" (V "$a") ;;
   "pv$b" ::= A "mbase" (V "$a") ;;
   "pv$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "pv" + 17 ;;
   ASSERT (V "pv$b" <=? V "pv" + 17 &&? V "pv" + 17 + 1 <=? V "pv$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "x") 1 !=? 0) (
    (G "ret_reassemble" ::= 0 ;;
     G "ret_reassemble$b" ::= 0 ;;
     G "ret_reassemble$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "first" + 0 ;;
   ASSERT (V "first$b" <=? V "first" + 0 &&? V "first" + 0 + 8 <=? V "first$e") ;;
   "cur" ::= A "mem" (V "$a") ;;
   "cur$b" ::= A "mbase" (V "$a") ;;
   "cur$e" ::= A "mend" (V "$a")) ;;
  CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "cur" + 0, V "cur$b", V "cur$e"] ;;
  ("m" ::= G "ret_pb_owner" + 0 ;;
   "m$b" ::= G "ret_pb_owner$b" ;;
   "m$e" ::= G "ret_pb_owner$e") ;;
  ("$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "fl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  IF (BV.band 32 (V "fl") 1 !=? 0) (
    "$a" ::= V "m" + 88 ;;
    ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
    "e" ::= A "mem" (V "$a") ;;
    "e$b" ::= A "mbase" (V "$a") ;;
    "e$e" ::= A "mend" (V "$a")) (
    "e" ::= V "m" + 96 ;;
    "e$b" ::= V "m$b" ;;
    "e$e" ::= V "m$e") ;;
  "dl" ::= BV.cast 32 (V "cur" - V "e") ;;
  WHEN (V "dl" >=? 2147483648) ("dl" ::= V "dl" - 4294967296) ;;
  ("$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
   "cur" ::= A "mem" (V "$a") ;;
   "cur$b" ::= A "mbase" (V "$a") ;;
   "cur$e" ::= A "mend" (V "$a")) ;;
  WHILE (V "cur" !=? V "first") (
    CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "cur" + 0, V "cur$b", V "cur$e"] ;;
    ("t" ::= G "ret_pb_owner" + 0 ;;
     "t$b" ::= G "ret_pb_owner$b" ;;
     "t$e" ::= G "ret_pb_owner$e") ;;
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
     "cur" ::= A "mem" (V "$a") ;;
     "cur$b" ::= A "mbase" (V "$a") ;;
     "cur$e" ::= A "mend" (V "$a")) ;;
    CALL "pb_join" [V "m" + 0, V "m$b", V "m$e", V "t" + 0, V "t$b", V "t$e"]) ;;
  ("$a" ::= V "first" + 0 ;;
   ASSERT (V "first$b" <=? V "first" + 0 &&? V "first" + 0 + 8 <=? V "first$e") ;;
   "cur" ::= A "mem" (V "$a") ;;
   "cur$b" ::= A "mbase" (V "$a") ;;
   "cur$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "m" + 32 ;;
   ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
   "fl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (BV.band 32 (V "fl") 1 !=? 0) (
    ("$a" ::= V "m" + 88 ;;
     ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
     "e" ::= A "mem" (V "$a") ;;
     "e$b" ::= A "mbase" (V "$a") ;;
     "e$e" ::= A "mend" (V "$a")) ;;
    "cur" ::= V "e" + V "dl" ;;
    "cur$b" ::= V "e$b" ;;
    "cur$e" ::= V "e$e") ;;
  ("ip" ::= V "cur" + 16 ;;
   "ip$b" ::= V "cur$b" ;;
   "ip$e" ::= V "cur$e") ;;
  ("$v" ::= V "nxt" ;;
   "$a" ::= V "ip" + 2 ;;
   ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "ip" + 1 ;;
   ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.band 8 (V "x") 254 ;;
   "$a" ::= V "ip" + 1 ;;
   ASSERT (V "ip$b" <=? V "ip" + 1 &&? V "ip" + 1 + 1 <=? V "ip$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "q" + 20 ;;
   ASSERT (V "q$b" <=? V "q" + 20 &&? V "q" + 20 + 4 <=? V "q$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "ip" + 12 ;;
   ASSERT (V "ip$b" <=? V "ip" + 12 &&? V "ip" + 12 + 4 <=? V "ip$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "q" + 24 ;;
   ASSERT (V "q$b" <=? V "q" + 24 &&? V "q" + 24 + 4 <=? V "q$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "ip" + 16 ;;
   ASSERT (V "ip$b" <=? V "ip" + 16 &&? V "ip" + 16 + 4 <=? V "ip$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  CALL "ring_del" [V "q" + 0, V "q$b", V "q$e"] ;;
  CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "q" + 0, V "q$b", V "q$e"] ;;
  ("e" ::= G "ret_pb_owner" + 0 ;;
   "e$b" ::= G "ret_pb_owner$b" ;;
   "e$e" ::= G "ret_pb_owner$e") ;;
  CALL "pb_put" [V "e" + 0, V "e$b", V "e$e"] ;;
  ("$a" ::= V "ip" + 0 ;;
   ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "y" >=? 2147483648) ("y" ::= V "y" - 4294967296)) ;;
  ("$v" ::= V "y" + BV.band 32 (V "x") 15 * 4 ;;
   "$a" ::= V "m" + 56 ;;
   ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "ip" + 0 ;;
   ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("d" ::= V "d" + -(BV.band 32 (V "x") 15 * 4) ;;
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
  (G "ret_reassemble" ::= V "ip" + 0 ;;
   G "ret_reassemble$b" ::= V "ip$b" ;;
   G "ret_reassemble$e" ::= V "ip$e") ;;
  RET

def pb_ownerBody : Cmd :=
  ("$a" ::= V "s" + 184 ;;
   ASSERT (V "s$b" <=? V "s" + 184 &&? V "s" + 184 + 8 <=? V "s$e") ;;
   "m" ::= A "mem" (V "$a") ;;
   "m$b" ::= A "mbase" (V "$a") ;;
   "m$e" ::= A "mend" (V "$a")) ;;
  WHILE (V "m" !=? V "s" + 184) (
    ("$a" ::= V "m" + 32 ;;
     ASSERT (V "m$b" <=? V "m" + 32 &&? V "m" + 32 + 4 <=? V "m$e") ;;
     "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    IF (BV.band 32 (V "f") 1 !=? 0) (
      ("$a" ::= V "m" + 88 ;;
       ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
       "e" ::= A "mem" (V "$a") ;;
       "e$b" ::= A "mbase" (V "$a") ;;
       "e$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "e" <=? V "p") (
        ("$a" ::= V "m" + 88 ;;
         ASSERT (V "m$b" <=? V "m" + 88 &&? V "m" + 88 + 8 <=? V "m$e") ;;
         "e" ::= A "mem" (V "$a") ;;
         "e$b" ::= A "mbase" (V "$a") ;;
         "e$e" ::= A "mend" (V "$a")) ;;
        (("$a" ::= V "m" + 36 ;;
          ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
          "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
        WHEN (V "p" <? V "e" + V "sz") (
          (G "ret_pb_owner" ::= V "m" + 0 ;;
           G "ret_pb_owner$b" ::= V "m$b" ;;
           G "ret_pb_owner$e" ::= V "m$e") ;;
          RET))) (
      WHEN (V "m" + 96 <=? V "p") (
        (("$a" ::= V "m" + 36 ;;
          ASSERT (V "m$b" <=? V "m" + 36 &&? V "m" + 36 + 4 <=? V "m$e") ;;
          "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "sz" >=? 2147483648) ("sz" ::= V "sz" - 4294967296)) ;;
        WHEN (V "p" <? V "m" + 96 + V "sz") (
          (G "ret_pb_owner" ::= V "m" + 0 ;;
           G "ret_pb_owner$b" ::= V "m$b" ;;
           G "ret_pb_owner$e" ::= V "m$e") ;;
          RET))) ;;
    "$a" ::= V "m" + 0 ;;
    ASSERT (V "m$b" <=? V "m" + 0 &&? V "m" + 0 + 8 <=? V "m$e") ;;
    "m" ::= A "mem" (V "$a") ;;
    "m$b" ::= A "mbase" (V "$a") ;;
    "m$e" ::= A "mend" (V "$a")) ;;
  G "ret_pb_owner" ::= 0 ;;
  G "ret_pb_owner$b" ::= 0 ;;
  G "ret_pb_owner$e" ::= 0

def chain_delBody : Cmd :=
  ("$a" ::= V "p" + 8 ;;
   ASSERT (V "p$b" <=? V "p" + 8 &&? V "p" + 8 + 8 <=? V "p$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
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
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "p" + 8 ;;
   ASSERT (V "p$b" <=? V "p" + 8 &&? V "p" + 8 + 8 <=? V "p$e") ;;
   "y" ::= A "mem" (V "$a") ;;
   "y$b" ::= A "mbase" (V "$a") ;;
   "y$e" ::= A "mend" (V "$a")) ;;
  "$v" ::= V "y" ;;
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
  SKIP

def chain_insBody : Cmd :=
  ("$v" ::= V "pv0" ;;
   "$a" ::= V "p" + 8 ;;
   ASSERT (V "p$b" <=? V "p" + 8 &&? V "p" + 8 + 8 <=? V "p$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "pv0$b" ;;
   "mend"⟦V "$a"⟧ ::= V "pv0$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "pv0" + 0 ;;
   ASSERT (V "pv0$b" <=? V "pv0" + 0 &&? V "pv0" + 0 + 8 <=? V "pv0$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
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
  ("$a" ::= V "pv0" + 0 ;;
   ASSERT (V "pv0$b" <=? V "pv0" + 0 &&? V "pv0" + 0 + 8 <=? V "pv0$e") ;;
   "x" ::= A "mem" (V "$a") ;;
   "x$b" ::= A "mbase" (V "$a") ;;
   "x$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "x" + 8 ;;
   ASSERT (V "x$b" <=? V "x" + 8 &&? V "x" + 8 + 8 <=? V "x$e") ;;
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
  "$v" ::= V "p" ;;
  "$a" ::= V "pv0" + 0 ;;
  ASSERT (V "pv0$b" <=? V "pv0" + 0 &&? V "pv0" + 0 + 8 <=? V "pv0$e") ;;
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

def chain_dropBody : Cmd :=
  ("first" ::= V "q" + -16 ;;
   "first$b" ::= V "q$b" ;;
   "first$e" ::= V "q$e") ;;
  ("$a" ::= V "first" + 0 ;;
   ASSERT (V "first$b" <=? V "first" + 0 &&? V "first" + 0 + 8 <=? V "first$e") ;;
   "cur" ::= A "mem" (V "$a") ;;
   "cur$b" ::= A "mbase" (V "$a") ;;
   "cur$e" ::= A "mend" (V "$a")) ;;
  WHILE (V "cur" !=? V "first") (
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
     "nx" ::= A "mem" (V "$a") ;;
     "nx$b" ::= A "mbase" (V "$a") ;;
     "nx$e" ::= A "mend" (V "$a")) ;;
    CALL "chain_del" [V "cur" + 0, V "cur$b", V "cur$e"] ;;
    CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "cur" + 0, V "cur$b", V "cur$e"] ;;
    ("m" ::= G "ret_pb_owner" + 0 ;;
     "m$b" ::= G "ret_pb_owner$b" ;;
     "m$e" ::= G "ret_pb_owner$e") ;;
    CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"] ;;
    "cur" ::= V "nx" + 0 ;;
    "cur$b" ::= V "nx$b" ;;
    "cur$e" ::= V "nx$e") ;;
  CALL "ring_del" [V "q" + 0, V "q$b", V "q$e"] ;;
  CALL "pb_owner" [V "s" + 0, V "s$b", V "s$e", V "q" + 0, V "q$b", V "q$e"] ;;
  ("m" ::= G "ret_pb_owner" + 0 ;;
   "m$b" ::= G "ret_pb_owner$b" ;;
   "m$e" ::= G "ret_pb_owner$e") ;;
  CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"]

def deliver_6Body : Cmd :=
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "d" + 2 ;;
   ASSERT (V "d$b" <=? V "d" + 2 &&? V "d" + 2 + 2 <=? V "d$e") ;;
   "il" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "h" ::= 7 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "ml") (
    ("$a" ::= V "d" + V "i" ;;
     ASSERT (V "d$b" <=? V "d" + V "i" &&? V "d" + V "i" + 1 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "h" ::= BV.add 32 (BV.mul 32 (V "h") 31) (V "x") ;;
    "i" ::= V "i" + 1) ;;
  CALL "put_rec" [6, V "hb", V "ml", V "il", V "h"] ;;
  CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"]

def deliver_17Body : Cmd :=
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "d" + 2 ;;
   ASSERT (V "d$b" <=? V "d" + 2 &&? V "d" + 2 + 2 <=? V "d$e") ;;
   "il" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "h" ::= 7 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "ml") (
    ("$a" ::= V "d" + V "i" ;;
     ASSERT (V "d$b" <=? V "d" + V "i" &&? V "d" + V "i" + 1 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "h" ::= BV.add 32 (BV.mul 32 (V "h") 31) (V "x") ;;
    "i" ::= V "i" + 1) ;;
  CALL "put_rec" [17, V "hb", V "ml", V "il", V "h"] ;;
  CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"]

def deliver_1Body : Cmd :=
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "ml" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ml" >=? 2147483648) ("ml" ::= V "ml" - 4294967296)) ;;
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "d" + 2 ;;
   ASSERT (V "d$b" <=? V "d" + 2 &&? V "d" + 2 + 2 <=? V "d$e") ;;
   "il" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "h" ::= 7 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "ml") (
    ("$a" ::= V "d" + V "i" ;;
     ASSERT (V "d$b" <=? V "d" + V "i" &&? V "d" + V "i" + 1 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "h" ::= BV.add 32 (BV.mul 32 (V "h") 31) (V "x") ;;
    "i" ::= V "i" + 1) ;;
  CALL "put_rec" [1, V "hb", V "ml", V "il", V "h"] ;;
  CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"]

/-- The input of the 32-bit network protocol with fragment reassembly
(`net_input` of the library code). The harness reads up to 8 records
(a flag byte, a 16-bit big-endian length, the packet), puts each into a
fresh packet buffer of one context at data offset 64, fills in the header
checksum when the flag asks for it and the header length is valid, and
passes it on. Its protocol handlers log their tag, the header length, the
buffer length, the length field and a digest of the bytes, then release the
buffer; its error reply logs the type and code. At most 12 log entries;
then the count of chains left and of allocated buffers. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_pb_get" : GVar), ("ret_pb_get$b" : GVar), ("ret_pb_get$e" : GVar), ("ret_g_alloc" : GVar), ("ret_g_alloc$b" : GVar), ("ret_g_alloc$e" : GVar), ("ret_ring_del" : GVar), ("ret_ring_ins" : GVar), ("ret_net_input" : GVar), ("ret_sum16" : GVar), ("ret_pb_trim" : GVar), ("ret_err_report" : GVar), ("ret_put_rec" : GVar), ("ret_pb_put" : GVar), ("ret_reassemble" : GVar), ("ret_reassemble$b" : GVar), ("ret_reassemble$e" : GVar), ("ret_pb_owner" : GVar), ("ret_pb_owner$b" : GVar), ("ret_pb_owner$e" : GVar), ("ret_chain_del" : GVar), ("ret_chain_ins" : GVar), ("ret_pb_join" : GVar), ("ret_pb_grow" : GVar), ("ret_g_resize" : GVar), ("ret_g_resize$b" : GVar), ("ret_g_resize$e" : GVar), ("ret_chain_drop" : GVar), ("ret_deliver_6" : GVar), ("ret_deliver_17" : GVar), ("ret_deliver_1" : GVar), ("h_nlog" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar)]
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
    (("main", proc [] [("pos" : Var), ("k" : Var), ("f" : Var), ("len" : Var), ("hl" : Var), ("sum" : Var), ("i" : Var), ("a" : Var), ("b" : Var), ("q" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("l" : Var), ("l$b" : Var), ("l$e" : Var), ("$a" : Var), ("$v" : Var)] mainBody) : PName × Proc),
    (("pb_get", proc ["s", "s$b", "s$e"] [("fl" : Var), ("mtu" : Var), ("na" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("f" : Var), ("f$b" : Var), ("f$e" : Var), ("u" : Var), ("u$b" : Var), ("u$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("$a" : Var), ("$v" : Var)] pb_getBody) : PName × Proc),
    (("g_alloc", proc ["sz"] ["r", "r$b", "r$e", "$a", "$v"] g_allocBody) : PName × Proc),
    (("ring_del", proc ["e", "e$b", "e$e"] ["x", "x$b", "x$e", "y", "y$b", "y$e", "z", "z$b", "z$e", "$a", "$v"] ring_delBody) : PName × Proc),
    (("ring_ins", proc ["e", "e$b", "e$e", "h", "h$b", "h$e"] ["x", "x$b", "x$e", "$a", "$v"] ring_insBody) : PName × Proc),
    (("net_input", proc ["m", "m$b", "m$e"] [("x" : Var), ("y" : Var), ("hb" : Var), ("ml" : Var), ("found" : Var), ("go" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("ip" : Var), ("ip$b" : Var), ("ip$e" : Var), ("l" : Var), ("l$b" : Var), ("l$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("h" : Var), ("h$b" : Var), ("h$e" : Var), ("$a" : Var), ("$v" : Var)] net_inputBody) : PName × Proc),
    (("sum16", proc ["m", "m$b", "m$e", "len"] ["odd", "swap", "sum", "acc", "ml", "rem", "x", "go", "fa", "data", "data$b", "data$e", "$a", "$v"] sum16Body) : PName × Proc),
    (("pb_trim", proc ["m", "m$b", "m$e", "len"] ["l", "d", "d$b", "d$e", "$a", "$v"] pb_trimBody) : PName × Proc),
    (("err_report", proc ["m", "m$b", "m$e", "ty", "cd", "mn"] ["$a", "$v"] err_reportBody) : PName × Proc),
    (("put_rec", proc ["a", "b", "c", "d", "e"] ["$a", "$v"] put_recBody) : PName × Proc),
    (("pb_put", proc ["m", "m$b", "m$e"] ["f", "na", "e", "e$b", "e$e", "c", "c$b", "c$e", "fq", "fq$b", "fq$e", "$a", "$v"] pb_putBody) : PName × Proc),
    (("reassemble", proc ["s", "s$b", "s$e", "ip", "ip$b", "ip$e", "q", "q$b", "q$e"] [("hb" : Var), ("i" : Var), ("nxt" : Var), ("x" : Var), ("y" : Var), ("z" : Var), ("fl" : Var), ("dl" : Var), ("go" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("first" : Var), ("first$b" : Var), ("first$e" : Var), ("cur" : Var), ("cur$b" : Var), ("cur$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("pq" : Var), ("pq$b" : Var), ("pq$e" : Var), ("pv" : Var), ("pv$b" : Var), ("pv$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("h" : Var), ("h$b" : Var), ("h$e" : Var), ("$a" : Var), ("$v" : Var)] reassembleBody) : PName × Proc),
    (("pb_owner", proc ["s", "s$b", "s$e", "p", "p$b", "p$e"] ["f", "sz", "m", "m$b", "m$e", "e", "e$b", "e$e", "$a", "$v"] pb_ownerBody) : PName × Proc),
    (("chain_del", proc ["p", "p$b", "p$e"] ["x", "x$b", "x$e", "y", "y$b", "y$e", "$a", "$v"] chain_delBody) : PName × Proc),
    (("chain_ins", proc ["p", "p$b", "p$e", "pv0", "pv0$b", "pv0$e"] ["x", "x$b", "x$e", "$a", "$v"] chain_insBody) : PName × Proc),
    (("pb_join", proc ["m", "m$b", "m$e", "n", "n$b", "n$e"] [("f" : Var), ("sz" : Var), ("room" : Var), ("ml" : Var), ("nl" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("nd" : Var), ("nd$b" : Var), ("nd$e" : Var), ("$a" : Var), ("$v" : Var)] pb_joinBody) : PName × Proc),
    (("pb_grow", proc ["m", "m$b", "m$e", "size"] ["f", "sz", "room", "gap", "k", "e", "e$b", "e$e", "d", "d$b", "d$e", "t", "t$b", "t$e", "$a", "$v"] pb_growBody) : PName × Proc),
    (("g_resize", proc ["p", "p$b", "p$e", "sz"] ["r", "r$b", "r$e", "$a", "$v"] g_resizeBody) : PName × Proc),
    (("chain_drop", proc ["s", "s$b", "s$e", "q", "q$b", "q$e"] ["first", "first$b", "first$e", "cur", "cur$b", "cur$e", "nx", "nx$b", "nx$e", "m", "m$b", "m$e", "$a", "$v"] chain_dropBody) : PName × Proc),
    (("deliver_6", proc ["m", "m$b", "m$e", "hb"] ["ml", "il", "h", "i", "x", "d", "d$b", "d$e", "$a", "$v"] deliver_6Body) : PName × Proc),
    (("deliver_17", proc ["m", "m$b", "m$e", "hb"] ["ml", "il", "h", "i", "x", "d", "d$b", "d$e", "$a", "$v"] deliver_17Body) : PName × Proc),
    (("deliver_1", proc ["m", "m$b", "m$e", "hb"] ["ml", "il", "h", "i", "x", "d", "d$b", "d$e", "$a", "$v"] deliver_1Body) : PName × Proc)]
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

end LHL.Bench.Memsafe.T8398
