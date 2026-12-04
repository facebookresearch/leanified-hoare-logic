/-
  memsafe benchmark `memsafe_413`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T413Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause WITH PCRE2-exception
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T413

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
  (CALL "galloc" [24] ;;
   (G "g_bounds" ::= G "ret_galloc" + 0 ;;
    G "g_bounds$b" ::= G "ret_galloc$b" ;;
    G "g_bounds$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 127 ;;
    "$a" ::= G "g_bounds" + 0 ;;
    ASSERT (G "g_bounds$b" <=? G "g_bounds" + 0 &&? G "g_bounds" + 0 + 4 <=? G "g_bounds$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2047 ;;
    "$a" ::= G "g_bounds" + 4 ;;
    ASSERT (G "g_bounds$b" <=? G "g_bounds" + 4 &&? G "g_bounds" + 4 + 4 <=? G "g_bounds$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 65535 ;;
    "$a" ::= G "g_bounds" + 8 ;;
    ASSERT (G "g_bounds$b" <=? G "g_bounds" + 8 &&? G "g_bounds" + 8 + 4 <=? G "g_bounds$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2097151 ;;
    "$a" ::= G "g_bounds" + 12 ;;
    ASSERT (G "g_bounds$b" <=? G "g_bounds" + 12 &&? G "g_bounds" + 12 + 4 <=? G "g_bounds$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 67108863 ;;
    "$a" ::= G "g_bounds" + 16 ;;
    ASSERT (G "g_bounds$b" <=? G "g_bounds" + 16 &&? G "g_bounds" + 16 + 4 <=? G "g_bounds$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2147483647 ;;
    "$a" ::= G "g_bounds" + 20 ;;
    ASSERT (G "g_bounds$b" <=? G "g_bounds" + 20 &&? G "g_bounds" + 20 + 4 <=? G "g_bounds$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "galloc" [4] ;;
   (G "g_bounds_n" ::= G "ret_galloc" + 0 ;;
    G "g_bounds_n$b" ::= G "ret_galloc$b" ;;
    G "g_bounds_n$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 6 ;;
    "$a" ::= G "g_bounds_n" + 0 ;;
    ASSERT (G "g_bounds_n$b" <=? G "g_bounds_n" + 0 &&? G "g_bounds_n" + 0 + 4 <=? G "g_bounds_n$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "galloc" [24] ;;
   (G "g_marks" ::= G "ret_galloc" + 0 ;;
    G "g_marks$b" ::= G "ret_galloc$b" ;;
    G "g_marks$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_marks" + 0 ;;
    ASSERT (G "g_marks$b" <=? G "g_marks" + 0 &&? G "g_marks" + 0 + 4 <=? G "g_marks$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 192 ;;
    "$a" ::= G "g_marks" + 4 ;;
    ASSERT (G "g_marks$b" <=? G "g_marks" + 4 &&? G "g_marks" + 4 + 4 <=? G "g_marks$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 224 ;;
    "$a" ::= G "g_marks" + 8 ;;
    ASSERT (G "g_marks$b" <=? G "g_marks" + 8 &&? G "g_marks" + 8 + 4 <=? G "g_marks$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 240 ;;
    "$a" ::= G "g_marks" + 12 ;;
    ASSERT (G "g_marks$b" <=? G "g_marks" + 12 &&? G "g_marks" + 12 + 4 <=? G "g_marks$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 248 ;;
    "$a" ::= G "g_marks" + 16 ;;
    ASSERT (G "g_marks$b" <=? G "g_marks" + 16 &&? G "g_marks" + 16 + 4 <=? G "g_marks$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   "$v" ::= 252 ;;
   "$a" ::= G "g_marks" + 20 ;;
   ASSERT (G "g_marks$b" <=? G "g_marks" + 20 &&? G "g_marks" + 20 + 4 <=? G "g_marks$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "g" ::= BV.udiv 64 (G "$n") 4 ;;
  IF (BV.mul 64 6 (V "g") !=? 0) (CALL "malloc" [BV.mul 64 6 (V "g")]) (CALL "malloc" [1]) ;;
  (G "h_out" ::= G "ret_malloc" + 0 ;;
   G "h_out$b" ::= G "ret_malloc$b" ;;
   G "h_out$e" ::= G "ret_malloc$e") ;;
  WHEN (G "h_out" ==? 0) (
    G "h_nomem" ::= 1 ;;
    RET) ;;
  ("q" ::= G "h_out" + 0 ;;
   "q$b" ::= G "h_out$b" ;;
   "q$e" ::= G "h_out$e") ;;
  "i" ::= 0 ;;
  WHILE (BV.add 64 (V "i") 4 <=? G "$n") (
    ("$a" ::= G "$in" + V "i" ;;
     ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
     "b0" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (V "i" + 1) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "i" + 1) &&? G "$in" + (V "i" + 1) + 1 <=? G "$in$e") ;;
     "b1" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (V "i" + 2) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "i" + 2) &&? G "$in" + (V "i" + 2) + 1 <=? G "$in$e") ;;
     "b2" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (V "i" + 3) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "i" + 3) &&? G "$in" + (V "i" + 3) + 1 <=? G "$in$e") ;;
     "b3" ::= A "mem" (V "$a") + 256 * 0) ;;
    "c" ::= BV.bor 32 (BV.bor 32 (V "b0") (BV.shl 32 (V "b1") 8)) (BV.bor 32 (BV.shl 32 (V "b2") 16) (BV.shl 32 (V "b3") 24)) ;;
    CALL "encode_point" [V "c", V "q" + 0, V "q$b", V "q$e"] ;;
    ("q" ::= V "q" + G "ret_encode_point" ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    "i" ::= BV.add 64 (V "i") 4) ;;
  G "h_len" ::= V "q" - G "h_out"

def encode_pointBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  ("$a" ::= G "g_bounds_n" + 0 ;;
   ASSERT (G "g_bounds_n$b" <=? G "g_bounds_n" + 0 &&? G "g_bounds_n" + 0 + 4 <=? G "g_bounds_n$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHILE (V "go" ==? 1 &&? V "i" <? V "k") (
    (("$a" ::= G "g_bounds" + 4 * V "i" ;;
      ASSERT (G "g_bounds$b" <=? G "g_bounds" + 4 * V "i" &&? G "g_bounds" + 4 * V "i" + 4 <=? G "g_bounds$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "v" >=? 2147483648) ("v" ::= V "v" - 4294967296)) ;;
    "x" ::= V "cv" ;;
    WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
    IF (V "x" <=? V "v") (
      "go" ::= 0) (
      "i" ::= BV.add 32 (V "i") 1 ;;
      "$a" ::= G "g_bounds_n" + 0 ;;
      ASSERT (G "g_bounds_n$b" <=? G "g_bounds_n" + 0 &&? G "g_bounds_n" + 0 + 4 <=? G "g_bounds_n$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0))))) ;;
  ("buf" ::= V "buf" + V "i" ;;
   "buf$b" ::= V "buf$b" ;;
   "buf$e" ::= V "buf$e") ;;
  "j" ::= V "i" ;;
  WHILE (V "j" !=? 0) (
    ("$v" ::= BV.bor 32 128 (BV.band 32 (V "cv") 63) ;;
     "$a" ::= V "buf" + 0 ;;
     ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("buf" ::= V "buf" + -1 ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    "cv" ::= BV.lshr 32 (V "cv") 6 ;;
    "j" ::= BV.sub 32 (V "j") 1) ;;
  (("$a" ::= G "g_marks" + 4 * V "i" ;;
    ASSERT (G "g_marks$b" <=? G "g_marks" + 4 * V "i" &&? G "g_marks" + 4 * V "i" + 4 <=? G "g_marks$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "v" >=? 2147483648) ("v" ::= V "v" - 4294967296)) ;;
  ("$v" ::= BV.bor 32 (V "v") (V "cv") ;;
   "$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_encode_point" ::= BV.add 32 (V "i") 1 ;;
  RET

/-- A writer of one code point as multi-byte text: the number of continuation
bytes `i` is the first index whose upper bound in `g_bounds` (six signed
32-bit entries, the count of them in the 32-bit cell `g_bounds_n`) is at
least the code point read as a signed 32-bit value; then `i` continuation
bytes from the end, six bits each, and the lead byte, `g_marks[i]` (six
signed 32-bit entries) or-ed with the bits left. Returns `i + 1`.

The harness writes every complete 4-byte group of the input, read
little-endian, one after the other into a buffer of 6 bytes per group (1
byte when there is none); `h_nomem` is 1 when that buffer cannot be
allocated, and nothing is written. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_encode_point" : GVar), ("h_len" : GVar), ("h_nomem" : GVar), ("g_bounds" : GVar), ("g_bounds$b" : GVar), ("g_bounds$e" : GVar), ("g_bounds_n" : GVar), ("g_bounds_n$b" : GVar), ("g_bounds_n$e" : GVar), ("g_marks" : GVar), ("g_marks$b" : GVar), ("g_marks$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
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
    ("main", proc [] ["g", "i", "b0", "b1", "b2", "b3", "c", "q", "q$b", "q$e", "$a", "$v"] mainBody),
    ("encode_point", proc ["cv", "buf", "buf$b", "buf$e"] ["i", "j", "k", "v", "x", "go", "$a", "$v"] encode_pointBody)]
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

end LHL.Bench.Memsafe.T413
