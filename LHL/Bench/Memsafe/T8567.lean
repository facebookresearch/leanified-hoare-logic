/-
  memsafe benchmark `memsafe_8567`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8567Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8567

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
  G "h_kind" ::= 0 ;;
  G "h_nrep" ::= 0 ;;
  WHEN (G "$n" >=? 2) (
    G "h_kind" ::= 1 ;;
    (CALL "galloc" [53] ;;
     (G "dh_consts" ::= G "ret_galloc" + 0 ;;
      G "dh_consts$b" ::= G "ret_galloc$b" ;;
      G "dh_consts$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 99 ;;
      "$a" ::= G "dh_consts" + (0 + 0) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 0) &&? G "dh_consts" + (0 + 0) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 130 ;;
      "$a" ::= G "dh_consts" + (0 + 1) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 1) &&? G "dh_consts" + (0 + 1) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 83 ;;
      "$a" ::= G "dh_consts" + (0 + 2) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 2) &&? G "dh_consts" + (0 + 2) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 99 ;;
      "$a" ::= G "dh_consts" + (0 + 3) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 3) &&? G "dh_consts" + (0 + 3) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 104 ;;
      "$a" ::= G "dh_consts" + (0 + 4) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 4) &&? G "dh_consts" + (0 + 4) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "dh_consts" + (0 + 5) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 5) &&? G "dh_consts" + (0 + 5) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "dh_consts" + (0 + 6) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 6) &&? G "dh_consts" + (0 + 6) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 112 ;;
      "$a" ::= G "dh_consts" + (0 + 7) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 7) &&? G "dh_consts" + (0 + 7) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 58 ;;
      "$a" ::= G "dh_consts" + (0 + 8) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 8) &&? G "dh_consts" + (0 + 8) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 47 ;;
      "$a" ::= G "dh_consts" + (0 + 9) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 9) &&? G "dh_consts" + (0 + 9) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 47 ;;
      "$a" ::= G "dh_consts" + (0 + 10) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 10) &&? G "dh_consts" + (0 + 10) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "dh_consts" + (0 + 11) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 11) &&? G "dh_consts" + (0 + 11) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 72 ;;
      "$a" ::= G "dh_consts" + (0 + 12) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 12) &&? G "dh_consts" + (0 + 12) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 84 ;;
      "$a" ::= G "dh_consts" + (0 + 13) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 13) &&? G "dh_consts" + (0 + 13) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 84 ;;
      "$a" ::= G "dh_consts" + (0 + 14) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 14) &&? G "dh_consts" + (0 + 14) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 80 ;;
      "$a" ::= G "dh_consts" + (0 + 15) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 15) &&? G "dh_consts" + (0 + 15) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 67 ;;
      "$a" ::= G "dh_consts" + (0 + 16) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 16) &&? G "dh_consts" + (0 + 16) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 108 ;;
      "$a" ::= G "dh_consts" + (0 + 17) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 17) &&? G "dh_consts" + (0 + 17) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 105 ;;
      "$a" ::= G "dh_consts" + (0 + 18) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 18) &&? G "dh_consts" + (0 + 18) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "dh_consts" + (0 + 19) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 19) &&? G "dh_consts" + (0 + 19) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 110 ;;
      "$a" ::= G "dh_consts" + (0 + 20) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 20) &&? G "dh_consts" + (0 + 20) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "dh_consts" + (0 + 21) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 21) &&? G "dh_consts" + (0 + 21) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 114 ;;
      "$a" ::= G "dh_consts" + (0 + 22) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 22) &&? G "dh_consts" + (0 + 22) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "dh_consts" + (0 + 23) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 23) &&? G "dh_consts" + (0 + 23) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 113 ;;
      "$a" ::= G "dh_consts" + (0 + 24) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 24) &&? G "dh_consts" + (0 + 24) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 117 ;;
      "$a" ::= G "dh_consts" + (0 + 25) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 25) &&? G "dh_consts" + (0 + 25) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "dh_consts" + (0 + 26) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 26) &&? G "dh_consts" + (0 + 26) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 115 ;;
      "$a" ::= G "dh_consts" + (0 + 27) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 27) &&? G "dh_consts" + (0 + 27) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "dh_consts" + (0 + 28) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 28) &&? G "dh_consts" + (0 + 28) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "dh_consts" + (0 + 29) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 29) &&? G "dh_consts" + (0 + 29) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 100 ;;
      "$a" ::= G "dh_consts" + (0 + 30) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 30) &&? G "dh_consts" + (0 + 30) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 32 ;;
      "$a" ::= G "dh_consts" + (0 + 31) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 31) &&? G "dh_consts" + (0 + 31) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 97 ;;
      "$a" ::= G "dh_consts" + (0 + 32) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 32) &&? G "dh_consts" + (0 + 32) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 100 ;;
      "$a" ::= G "dh_consts" + (0 + 33) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 33) &&? G "dh_consts" + (0 + 33) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 100 ;;
      "$a" ::= G "dh_consts" + (0 + 34) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 34) &&? G "dh_consts" + (0 + 34) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 114 ;;
      "$a" ::= G "dh_consts" + (0 + 35) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 35) &&? G "dh_consts" + (0 + 35) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "dh_consts" + (0 + 36) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 36) &&? G "dh_consts" + (0 + 36) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 115 ;;
      "$a" ::= G "dh_consts" + (0 + 37) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 37) &&? G "dh_consts" + (0 + 37) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 115 ;;
      "$a" ::= G "dh_consts" + (0 + 38) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 38) &&? G "dh_consts" + (0 + 38) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 32 ;;
      "$a" ::= G "dh_consts" + (0 + 39) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 39) &&? G "dh_consts" + (0 + 39) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 110 ;;
      "$a" ::= G "dh_consts" + (0 + 40) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 40) &&? G "dh_consts" + (0 + 40) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 111 ;;
      "$a" ::= G "dh_consts" + (0 + 41) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 41) &&? G "dh_consts" + (0 + 41) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "dh_consts" + (0 + 42) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 42) &&? G "dh_consts" + (0 + 42) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 32 ;;
      "$a" ::= G "dh_consts" + (0 + 43) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 43) &&? G "dh_consts" + (0 + 43) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 97 ;;
      "$a" ::= G "dh_consts" + (0 + 44) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 44) &&? G "dh_consts" + (0 + 44) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 118 ;;
      "$a" ::= G "dh_consts" + (0 + 45) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 45) &&? G "dh_consts" + (0 + 45) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 97 ;;
      "$a" ::= G "dh_consts" + (0 + 46) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 46) &&? G "dh_consts" + (0 + 46) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 105 ;;
      "$a" ::= G "dh_consts" + (0 + 47) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 47) &&? G "dh_consts" + (0 + 47) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 108 ;;
      "$a" ::= G "dh_consts" + (0 + 48) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 48) &&? G "dh_consts" + (0 + 48) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 97 ;;
      "$a" ::= G "dh_consts" + (0 + 49) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 49) &&? G "dh_consts" + (0 + 49) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 98 ;;
      "$a" ::= G "dh_consts" + (0 + 50) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 50) &&? G "dh_consts" + (0 + 50) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 108 ;;
      "$a" ::= G "dh_consts" + (0 + 51) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 51) &&? G "dh_consts" + (0 + 51) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 101 ;;
      "$a" ::= G "dh_consts" + (0 + 52) ;;
      ASSERT (G "dh_consts$b" <=? G "dh_consts" + (0 + 52) &&? G "dh_consts" + (0 + 52) + 1 <=? G "dh_consts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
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
    CALL "calloc" [39, 8] ;;
    (G "h_lg" ::= G "ret_calloc" + 0 ;;
     G "h_lg$b" ::= G "ret_calloc$b" ;;
     G "h_lg$e" ::= G "ret_calloc$e") ;;
    ("$v" ::= 251789322 ;;
     "$a" ::= V "s" + 68 ;;
     ASSERT (V "s$b" <=? V "s" + 68 &&? V "s" + 68 + 4 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 50462730 ;;
     "$a" ::= V "s" + 72 ;;
     ASSERT (V "s$b" <=? V "s" + 72 &&? V "s" + 72 + 4 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 8 (V "a") 1 !=? 0) (
      "$v" ::= 1 ;;
      "$a" ::= V "s" + 132 ;;
      ASSERT (V "s$b" <=? V "s" + 132 &&? V "s" + 132 + 4 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
    WHEN (BV.band 8 (V "a") 2 !=? 0) (
      IF (BV.band 8 (V "a") 4 !=? 0) (
        CALL "malloc" [25] ;;
        ("t" ::= G "ret_malloc" + 0 ;;
         "t$b" ::= G "ret_malloc$b" ;;
         "t$e" ::= G "ret_malloc$e") ;;
        ("$v" ::= 104 ;;
         "$a" ::= V "t" + (0 + 0) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 0) &&? V "t" + (0 + 0) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 116 ;;
         "$a" ::= V "t" + (0 + 1) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 1) &&? V "t" + (0 + 1) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 116 ;;
         "$a" ::= V "t" + (0 + 2) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 2) &&? V "t" + (0 + 2) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 112 ;;
         "$a" ::= V "t" + (0 + 3) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 3) &&? V "t" + (0 + 3) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 58 ;;
         "$a" ::= V "t" + (0 + 4) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 4) &&? V "t" + (0 + 4) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 47 ;;
         "$a" ::= V "t" + (0 + 5) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 5) &&? V "t" + (0 + 5) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 47 ;;
         "$a" ::= V "t" + (0 + 6) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 6) &&? V "t" + (0 + 6) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 49 ;;
         "$a" ::= V "t" + (0 + 7) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 7) &&? V "t" + (0 + 7) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 48 ;;
         "$a" ::= V "t" + (0 + 8) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 8) &&? V "t" + (0 + 8) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 46 ;;
         "$a" ::= V "t" + (0 + 9) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 9) &&? V "t" + (0 + 9) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 48 ;;
         "$a" ::= V "t" + (0 + 10) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 10) &&? V "t" + (0 + 10) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 46 ;;
         "$a" ::= V "t" + (0 + 11) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 11) &&? V "t" + (0 + 11) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 50 ;;
         "$a" ::= V "t" + (0 + 12) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 12) &&? V "t" + (0 + 12) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 46 ;;
         "$a" ::= V "t" + (0 + 13) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 13) &&? V "t" + (0 + 13) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 50 ;;
         "$a" ::= V "t" + (0 + 14) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 14) &&? V "t" + (0 + 14) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 47 ;;
         "$a" ::= V "t" + (0 + 15) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 15) &&? V "t" + (0 + 15) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 98 ;;
         "$a" ::= V "t" + (0 + 16) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 16) &&? V "t" + (0 + 16) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 111 ;;
         "$a" ::= V "t" + (0 + 17) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 17) &&? V "t" + (0 + 17) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 111 ;;
         "$a" ::= V "t" + (0 + 18) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 18) &&? V "t" + (0 + 18) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 116 ;;
         "$a" ::= V "t" + (0 + 19) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 19) &&? V "t" + (0 + 19) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 46 ;;
         "$a" ::= V "t" + (0 + 20) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 20) &&? V "t" + (0 + 20) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 101 ;;
         "$a" ::= V "t" + (0 + 21) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 21) &&? V "t" + (0 + 21) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 102 ;;
         "$a" ::= V "t" + (0 + 22) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 22) &&? V "t" + (0 + 22) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 105 ;;
         "$a" ::= V "t" + (0 + 23) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 23) &&? V "t" + (0 + 23) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 0 ;;
         "$a" ::= V "t" + (0 + 24) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 24) &&? V "t" + (0 + 24) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        SKIP) (
        CALL "malloc" [6] ;;
        ("t" ::= G "ret_malloc" + 0 ;;
         "t$b" ::= G "ret_malloc$b" ;;
         "t$e" ::= G "ret_malloc$e") ;;
        ("$v" ::= 112 ;;
         "$a" ::= V "t" + (0 + 0) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 0) &&? V "t" + (0 + 0) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 120 ;;
         "$a" ::= V "t" + (0 + 1) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 1) &&? V "t" + (0 + 1) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 101 ;;
         "$a" ::= V "t" + (0 + 2) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 2) &&? V "t" + (0 + 2) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 46 ;;
         "$a" ::= V "t" + (0 + 3) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 3) &&? V "t" + (0 + 3) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 48 ;;
         "$a" ::= V "t" + (0 + 4) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 4) &&? V "t" + (0 + 4) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 0 ;;
         "$a" ::= V "t" + (0 + 5) ;;
         ASSERT (V "t$b" <=? V "t" + (0 + 5) &&? V "t" + (0 + 5) + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        SKIP) ;;
      "$v" ::= V "t" ;;
      "$a" ::= V "s" + 416 ;;
      ASSERT (V "s$b" <=? V "s" + 416 &&? V "s" + 416 + 8 <=? V "s$e") ;;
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
    WHEN (BV.band 8 (V "a") 8 !=? 0) (
      ("$v" ::= 103 ;;
       "$a" ::= V "s" + (96 + 0) ;;
       ASSERT (V "s$b" <=? V "s" + (96 + 0) &&? V "s" + (96 + 0) + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 117 ;;
       "$a" ::= V "s" + (96 + 1) ;;
       ASSERT (V "s$b" <=? V "s" + (96 + 1) &&? V "s" + (96 + 1) + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 101 ;;
       "$a" ::= V "s" + (96 + 2) ;;
       ASSERT (V "s$b" <=? V "s" + (96 + 2) &&? V "s" + (96 + 2) + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 115 ;;
       "$a" ::= V "s" + (96 + 3) ;;
       ASSERT (V "s$b" <=? V "s" + (96 + 3) &&? V "s" + (96 + 3) + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 116 ;;
       "$a" ::= V "s" + (96 + 4) ;;
       ASSERT (V "s$b" <=? V "s" + (96 + 4) &&? V "s" + (96 + 4) + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 45 ;;
       "$a" ::= V "s" + (96 + 5) ;;
       ASSERT (V "s$b" <=? V "s" + (96 + 5) &&? V "s" + (96 + 5) + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 97 ;;
       "$a" ::= V "s" + (96 + 6) ;;
       ASSERT (V "s$b" <=? V "s" + (96 + 6) &&? V "s" + (96 + 6) + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 0 ;;
       "$a" ::= V "s" + (96 + 7) ;;
       ASSERT (V "s$b" <=? V "s" + (96 + 7) &&? V "s" + (96 + 7) + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      SKIP) ;;
    WHEN (BV.band 8 (V "a") 16 !=? 0) (
      (CALL "malloc" [12] ;;
       ("t" ::= G "ret_malloc" + 0 ;;
        "t$b" ::= G "ret_malloc$b" ;;
        "t$e" ::= G "ret_malloc$e") ;;
       ("$v" ::= 101 ;;
        "$a" ::= V "t" + (0 + 0) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 0) &&? V "t" + (0 + 0) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 120 ;;
        "$a" ::= V "t" + (0 + 1) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 1) &&? V "t" + (0 + 1) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 97 ;;
        "$a" ::= V "t" + (0 + 2) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 2) &&? V "t" + (0 + 2) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 109 ;;
        "$a" ::= V "t" + (0 + 3) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 3) &&? V "t" + (0 + 3) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 112 ;;
        "$a" ::= V "t" + (0 + 4) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 4) &&? V "t" + (0 + 4) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 108 ;;
        "$a" ::= V "t" + (0 + 5) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 5) &&? V "t" + (0 + 5) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 101 ;;
        "$a" ::= V "t" + (0 + 6) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 6) &&? V "t" + (0 + 6) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 46 ;;
        "$a" ::= V "t" + (0 + 7) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 7) &&? V "t" + (0 + 7) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 108 ;;
        "$a" ::= V "t" + (0 + 8) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 8) &&? V "t" + (0 + 8) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 97 ;;
        "$a" ::= V "t" + (0 + 9) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 9) &&? V "t" + (0 + 9) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 110 ;;
        "$a" ::= V "t" + (0 + 10) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 10) &&? V "t" + (0 + 10) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 0 ;;
        "$a" ::= V "t" + (0 + 11) ;;
        ASSERT (V "t$b" <=? V "t" + (0 + 11) &&? V "t" + (0 + 11) + 1 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       SKIP) ;;
      "$v" ::= V "t" ;;
      "$a" ::= V "s" + 440 ;;
      ASSERT (V "s$b" <=? V "s" + 440 &&? V "s" + 440 + 8 <=? V "s$e") ;;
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
    WHEN (BV.band 8 (V "a") 32 !=? 0) (
      ("$a" ::= G "$in" + 1 ;;
       ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "s" + 424 ;;
       ASSERT (V "s$b" <=? V "s" + 424 &&? V "s" + 424 + 4 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      IF (V "x" !=? 0) (CALL "malloc" [V "x"]) (CALL "malloc" [1]) ;;
      ("t" ::= G "ret_malloc" + 0 ;;
       "t$b" ::= G "ret_malloc$b" ;;
       "t$e" ::= G "ret_malloc$e") ;;
      ("$v" ::= V "t" ;;
       "$a" ::= V "s" + 432 ;;
       ASSERT (V "s$b" <=? V "s" + 432 &&? V "s" + 432 + 8 <=? V "s$e") ;;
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
      "i" ::= 0 ;;
      WHILE (V "i" <? V "x") (
        ("$v" ::= 65 + V "i" % 26 ;;
         "$a" ::= V "t" + V "i" ;;
         ASSERT (V "t$b" <=? V "t" + V "i" &&? V "t" + V "i" + 1 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "i" ::= V "i" + 1)) ;;
    WHEN (BV.band 8 (V "a") 64 !=? 0) (
      "$v" ::= 1 ;;
      "$a" ::= V "s" + 64 ;;
      ASSERT (V "s$b" <=? V "s" + 64 &&? V "s" + 64 + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "pos" ::= 2 ;;
    "k" ::= 0 ;;
    WHILE (V "pos" + 4 <=? G "$n" &&? V "k" <? 6) (
      ("$a" ::= G "$in" + (V "pos" + 3) ;;
       ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 3) &&? G "$in" + (V "pos" + 3) + 1 <=? G "$in$e") ;;
       "len" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (G "$n" - V "pos" - 4 <? V "len") ("len" ::= G "$n" - V "pos" - 4) ;;
      CALL "pb_get" [V "s" + 0, V "s$b", V "s$e"] ;;
      ("m" ::= G "ret_pb_get" + 0 ;;
       "m$b" ::= G "ret_pb_get$b" ;;
       "m$e" ::= G "ret_pb_get$e") ;;
      ("$a" ::= V "m" + 48 ;;
       ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
       "d" ::= A "mem" (V "$a") ;;
       "d$b" ::= A "mbase" (V "$a") ;;
       "d$e" ::= A "mend" (V "$a")) ;;
      CALL "memset" [V "d" + 0, V "d$b", V "d$e", 0, 268 + V "len"] ;;
      ("$a" ::= G "$in" + V "pos" ;;
       ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "d" + 28 ;;
       ASSERT (V "d$b" <=? V "d" + 28 &&? V "d" + 28 + 1 <=? V "d$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 1 ;;
       "$a" ::= V "d" + 29 ;;
       ASSERT (V "d$b" <=? V "d" + 29 &&? V "d" + 29 + 1 <=? V "d$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 6 ;;
       "$a" ::= V "d" + 30 ;;
       ASSERT (V "d$b" <=? V "d" + 30 &&? V "d" + 30 + 1 <=? V "d$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= G "$in" + (V "pos" + 1) ;;
       ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1) &&? G "$in" + (V "pos" + 1) + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "d" + 32 ;;
       ASSERT (V "d$b" <=? V "d" + 32 &&? V "d" + 32 + 1 <=? V "d$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= G "$in" + (V "pos" + 2) ;;
       ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 2) &&? G "$in" + (V "pos" + 2) + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "x" !=? 0) (
        ("$v" ::= 10 ;;
         "$a" ::= V "d" + 40 ;;
         ASSERT (V "d$b" <=? V "d" + 40 &&? V "d" + 40 + 1 <=? V "d$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 2 ;;
         "$a" ::= V "d" + 42 ;;
         ASSERT (V "d$b" <=? V "d" + 42 &&? V "d" + 42 + 1 <=? V "d$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "$v" ::= V "x" ;;
        "$a" ::= V "d" + 43 ;;
        ASSERT (V "d$b" <=? V "d" + 43 &&? V "d" + 43 + 1 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
      (("$v" ::= 82 ;;
        "$a" ::= V "d" + (56 + 0) ;;
        ASSERT (V "d$b" <=? V "d" + (56 + 0) &&? V "d" + (56 + 0) + 1 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 84 ;;
        "$a" ::= V "d" + (56 + 1) ;;
        ASSERT (V "d$b" <=? V "d" + (56 + 1) &&? V "d" + (56 + 1) + 1 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 0 ;;
        "$a" ::= V "d" + (56 + 2) ;;
        ASSERT (V "d$b" <=? V "d" + (56 + 2) &&? V "d" + (56 + 2) + 1 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 18 ;;
        "$a" ::= V "d" + (56 + 3) ;;
        ASSERT (V "d$b" <=? V "d" + (56 + 3) &&? V "d" + (56 + 3) + 1 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       ("$v" ::= 52 ;;
        "$a" ::= V "d" + (56 + 4) ;;
        ASSERT (V "d$b" <=? V "d" + (56 + 4) &&? V "d" + (56 + 4) + 1 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       SKIP) ;;
      ("$a" ::= G "$in" + (V "pos" + 1) ;;
       ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1) &&? G "$in" + (V "pos" + 1) + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "d" + 61 ;;
       ASSERT (V "d$b" <=? V "d" + 61 &&? V "d" + 61 + 1 <=? V "d$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("y" ::= G "$in" + (V "pos" + 4) ;;
       "y$b" ::= G "$in$b" ;;
       "y$e" ::= G "$in$e") ;;
      ("t" ::= V "d" + 264 ;;
       "t$b" ::= V "d$b" ;;
       "t$e" ::= V "d$e") ;;
      CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "y" + 0, V "y$b", V "y$e", V "len"] ;;
      ("$v" ::= 264 + V "len" ;;
       "$a" ::= V "m" + 56 ;;
       ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      CALL "boot_input" [V "m" + 0, V "m$b", V "m$e"] ;;
      CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"] ;;
      "pos" ::= V "pos" + 4 + V "len" ;;
      "k" ::= V "k" + 1) ;;
    ("$v" ::= G "h_nrep" ;;
     "$a" ::= G "h_lg" + 288 ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + 288 &&? G "h_lg" + 288 + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("t" ::= V "s" + 282 ;;
     "t$b" ::= V "s$b" ;;
     "t$e" ::= V "s$e") ;;
    CALL "digest" [V "t" + 0, V "t$b", V "t$e", 128] ;;
    ("$v" ::= G "ret_digest" ;;
     "$a" ::= G "h_lg" + 296 ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + 296 &&? G "h_lg" + 296 + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("t" ::= V "s" + 5128 ;;
     "t$b" ::= V "s$b" ;;
     "t$e" ::= V "s$e") ;;
    CALL "digest" [V "t" + 0, V "t$b", V "t$e", 452] ;;
    "$v" ::= G "ret_digest" ;;
    "$a" ::= G "h_lg" + 304 ;;
    ASSERT (G "h_lg$b" <=? G "h_lg" + 304 &&? G "h_lg" + 304 + 8 <=? G "h_lg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP)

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

def boot_inputBody : Cmd :=
  CALL "pb_at_least" [V "m" + 0, V "m$b", V "m$e", 264] ;;
  ("bp" ::= G "ret_pb_at_least" + 0 ;;
   "bp$b" ::= G "ret_pb_at_least$b" ;;
   "bp$e" ::= G "ret_pb_at_least$e") ;;
  ("$a" ::= V "m" + 64 ;;
   ASSERT (V "m$b" <=? V "m" + 64 &&? V "m" + 64 + 8 <=? V "m$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "s" + 64 ;;
   ASSERT (V "s$b" <=? V "s" + 64 &&? V "s" + 64 + 1 <=? V "s$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0 &&? V "bp" !=? 0) (
    ("$a" ::= V "bp" + 28 ;;
     ASSERT (V "bp$b" <=? V "bp" + 28 &&? V "bp" + 28 + 1 <=? V "bp$e") ;;
     "op" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "op" ==? 1) (
      CALL "pb_end" [V "m" + 0, V "m$b", V "m$e"] ;;
      CALL "boot_answer" [V "s" + 0, V "s$b", V "s$e", V "bp" + 0, V "bp$b", V "bp$e", G "ret_pb_end" + 0, G "ret_pb_end$b", G "ret_pb_end$e"]))

def pb_at_leastBody : Cmd :=
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
  IF (V "len" <=? BV.cast 64 (V "l")) (
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    (G "ret_pb_at_least" ::= V "d" + 0 ;;
     G "ret_pb_at_least$b" ::= V "d$b" ;;
     G "ret_pb_at_least$e" ::= V "d$e") ;;
    RET) (
    G "ret_pb_at_least" ::= 0 ;;
    G "ret_pb_at_least$b" ::= 0 ;;
    G "ret_pb_at_least$e" ::= 0)

def pb_endBody : Cmd :=
  ("$a" ::= V "m" + 48 ;;
   ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  (("$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "l" >=? 2147483648) ("l" ::= V "l" - 4294967296)) ;;
  G "ret_pb_end" ::= V "d" + V "l" ;;
  G "ret_pb_end$b" ::= V "d$b" ;;
  G "ret_pb_end$e" ::= V "d$e"

def boot_answerBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("bc" ::= 0 ;;
    "bc$b" ::= 0 ;;
    "bc$e" ::= 0) ;;
   (CALL "alloca" [16] ;;
    "sa" ::= G "ret_alloca" + 0 ;;
    "sa$b" ::= G "ret_alloca$b" ;;
    "sa$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [16] ;;
    "da" ::= G "ret_alloca" + 0 ;;
    "da$b" ::= G "ret_alloca$b" ;;
    "da$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "rq" ::= G "ret_alloca" + 0 ;;
    "rq$b" ::= G "ret_alloca$b" ;;
    "rq$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "pty" ::= G "ret_alloca" + 0 ;;
    "pty$b" ::= G "ret_alloca$b" ;;
    "pty$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [6] ;;
    "eth" ::= G "ret_alloca" + 0 ;;
    "eth$b" ::= G "ret_alloca$b" ;;
    "eth$e" ::= G "ret_alloca$e") ;;
   CALL "scan_fields" [V "bp" + 0, V "bp$b", V "bp$e", V "stop" + 0, V "stop$b", V "stop$e", V "pty" + 0, V "pty$b", V "pty$e", V "rq" + 0, V "rq$b", V "rq$e"] ;;
   (("$a" ::= V "pty" + 0 ;;
     ASSERT (V "pty$b" <=? V "pty" + 0 &&? V "pty" + 0 + 4 <=? V "pty$e") ;;
     "ty" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "ty" >=? 2147483648) ("ty" ::= V "ty" - 4294967296)) ;;
   WHEN (V "ty" ==? 0) (
     "$v" ::= 3 ;;
     "$a" ::= V "pty" + 0 ;;
     ASSERT (V "pty$b" <=? V "pty" + 0 &&? V "pty" + 0 + 4 <=? V "pty$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   (("$a" ::= V "pty" + 0 ;;
     ASSERT (V "pty$b" <=? V "pty" + 0 &&? V "pty" + 0 + 4 <=? V "pty$e") ;;
     "ty" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "ty" >=? 2147483648) ("ty" ::= V "ty" - 4294967296)) ;;
   WHEN (V "ty" !=? 1 &&? V "ty" !=? 3) (
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("k" ::= V "bp" + 56 ;;
    "k$b" ::= V "bp$b" ;;
    "k$e" ::= V "bp$e") ;;
   CALL "memcpy" [V "eth" + 0, V "eth$b", V "eth$e", V "k" + 0, V "k$b", V "k$e", 6] ;;
   CALL "pb_get" [V "s" + 0, V "s$b", V "s$e"] ;;
   ("m" ::= G "ret_pb_get" + 0 ;;
    "m$b" ::= G "ret_pb_get$b" ;;
    "m$e" ::= G "ret_pb_get$e") ;;
   WHEN (V "m" ==? 0) (
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("d" ::= V "d" + 16 ;;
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
   CALL "pb_grow" [V "m" + 0, V "m$b", V "m$e", 576] ;;
   ("$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "rbp" ::= A "mem" (V "$a") ;;
    "rbp$b" ::= A "mbase" (V "$a") ;;
    "rbp$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "m" + 48 ;;
    ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("d" ::= V "d" + 28 ;;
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
   CALL "memset" [V "rbp" + 0, V "rbp$b", V "rbp$e", 0, 576] ;;
   "cpy" ::= 0 ;;
   "nn" ::= 0 ;;
   (("$a" ::= V "pty" + 0 ;;
     ASSERT (V "pty$b" <=? V "pty" + 0 &&? V "pty" + 0 + 4 <=? V "pty$e") ;;
     "ty" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "ty" >=? 2147483648) ("ty" ::= V "ty" - 4294967296)) ;;
   ("$a" ::= V "rq" + 0 ;;
    ASSERT (V "rq$b" <=? V "rq" + 0 &&? V "rq" + 0 + 4 <=? V "rq$e") ;;
    "ra" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (V "ty" ==? 1) (
     WHEN (V "ra" !=? 0) (
       CALL "lease_ask" [V "s" + 0, V "s$b", V "s$e", V "rq" + 0, V "rq$b", V "rq$e", V "eth" + 0, V "eth$b", V "eth$e"] ;;
       ("bc" ::= G "ret_lease_ask" + 0 ;;
        "bc$b" ::= G "ret_lease_ask$b" ;;
        "bc$e" ::= G "ret_lease_ask$e") ;;
       WHEN (V "bc" !=? 0) (
         ("$a" ::= V "rq" + 0 ;;
          ASSERT (V "rq$b" <=? V "rq" + 0 &&? V "rq" + 0 + 4 <=? V "rq$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         "$v" ::= V "x" ;;
         "$a" ::= V "da" + 4 ;;
         ASSERT (V "da$b" <=? V "da" + 4 &&? V "da" + 4 + 4 <=? V "da$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP)) ;;
     IF (V "bc" ==? 0) ("nn" ::= 1) ("cpy" ::= 1)) (
     IF (V "ra" !=? 0) (
       CALL "lease_ask" [V "s" + 0, V "s$b", V "s$e", V "rq" + 0, V "rq$b", V "rq$e", V "eth" + 0, V "eth$b", V "eth$e"] ;;
       ("bc" ::= G "ret_lease_ask" + 0 ;;
        "bc$b" ::= G "ret_lease_ask$b" ;;
        "bc$e" ::= G "ret_lease_ask$e") ;;
       IF (V "bc" !=? 0) (
         ("$a" ::= V "rq" + 0 ;;
          ASSERT (V "rq$b" <=? V "rq" + 0 &&? V "rq" + 0 + 4 <=? V "rq$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         ("$v" ::= V "x" ;;
          "$a" ::= V "da" + 4 ;;
          ASSERT (V "da$b" <=? V "da" + 4 &&? V "da" + 4 + 4 <=? V "da$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
         ("k" ::= V "bc" + 2 ;;
          "k$b" ::= V "bc$b" ;;
          "k$e" ::= V "bc$e") ;;
         CALL "memcpy" [V "k" + 0, V "k$b", V "k$e", V "eth" + 0, V "eth$b", V "eth$e", 6]) (
         "$v" ::= 4294967295 ;;
         "$a" ::= V "da" + 4 ;;
         ASSERT (V "da$b" <=? V "da" + 4 &&? V "da" + 4 + 4 <=? V "da$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP)) (
       ("k" ::= V "da" + 4 ;;
        "k$b" ::= V "da$b" ;;
        "k$e" ::= V "da$e") ;;
       ("nm" ::= V "bp" + 56 ;;
        "nm$b" ::= V "bp$b" ;;
        "nm$e" ::= V "bp$e") ;;
       CALL "lease_find" [V "s" + 0, V "s$b", V "s$e", V "k" + 0, V "k$b", V "k$e", V "nm" + 0, V "nm$b", V "nm$e"] ;;
       ("bc" ::= G "ret_lease_find" + 0 ;;
        "bc$b" ::= G "ret_lease_find$b" ;;
        "bc$e" ::= G "ret_lease_find$e") ;;
       WHEN (V "bc" ==? 0) ("nn" ::= 1))) ;;
   WHEN (V "nn" ==? 1) (
     ("k" ::= V "da" + 4 ;;
      "k$b" ::= V "da$b" ;;
      "k$e" ::= V "da$e") ;;
     CALL "lease_any" [V "s" + 0, V "s$b", V "s$e", V "k" + 0, V "k$b", V "k$e", V "eth" + 0, V "eth$b", V "eth$e"] ;;
     ("bc" ::= G "ret_lease_any" + 0 ;;
      "bc$b" ::= G "ret_lease_any$b" ;;
      "bc$e" ::= G "ret_lease_any$e") ;;
     WHEN (V "bc" ==? 0) (
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "cpy" ::= 1) ;;
   WHEN (V "cpy" ==? 1) (
     ("k" ::= V "bc" + 2 ;;
      "k$b" ::= V "bc$b" ;;
      "k$e" ::= V "bc$e") ;;
     CALL "memcpy" [V "k" + 0, V "k$b", V "k$e", V "eth" + 0, V "eth$b", V "eth$e", 6]) ;;
   ("$a" ::= V "da" + 4 ;;
    ASSERT (V "da$b" <=? V "da" + 4 &&? V "da" + 4 + 4 <=? V "da$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   CALL "nb_learn" [V "s" + 0, V "s$b", V "s$e", V "x", V "eth" + 0, V "eth$b", V "eth$e"] ;;
   ("$a" ::= V "s" + 24 ;;
    ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 4 <=? V "s$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "sa" + 4 ;;
    ASSERT (V "sa$b" <=? V "sa" + 4 &&? V "sa" + 4 + 4 <=? V "sa$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 67 255) 8) (BV.lshr 16 (BV.band 16 67 65280) 8) ;;
    "$a" ::= V "sa" + 2 ;;
    ASSERT (V "sa$b" <=? V "sa" + 2 &&? V "sa" + 2 + 2 <=? V "sa$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 68 255) 8) (BV.lshr 16 (BV.band 16 68 65280) 8) ;;
    "$a" ::= V "da" + 2 ;;
    ASSERT (V "da$b" <=? V "da" + 2 &&? V "da" + 2 + 2 <=? V "da$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= V "rbp" + 28 ;;
    ASSERT (V "rbp$b" <=? V "rbp" + 28 &&? V "rbp" + 28 + 1 <=? V "rbp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$a" ::= V "bp" + 32 ;;
    ASSERT (V "bp$b" <=? V "bp" + 32 &&? V "bp" + 32 + 4 <=? V "bp$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "rbp" + 32 ;;
    ASSERT (V "rbp$b" <=? V "rbp" + 32 &&? V "rbp" + 32 + 4 <=? V "rbp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= V "rbp" + (28 + 1) ;;
    ASSERT (V "rbp$b" <=? V "rbp" + (28 + 1) &&? V "rbp" + (28 + 1) + 1 <=? V "rbp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 6 ;;
    "$a" ::= V "rbp" + (28 + 2) ;;
    ASSERT (V "rbp$b" <=? V "rbp" + (28 + 2) &&? V "rbp" + (28 + 2) + 1 <=? V "rbp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("k" ::= V "rbp" + 56 ;;
    "k$b" ::= V "rbp$b" ;;
    "k$e" ::= V "rbp$e") ;;
   ("nm" ::= V "bp" + 56 ;;
    "nm$b" ::= V "bp$b" ;;
    "nm$e" ::= V "bp$e") ;;
   CALL "memcpy" [V "k" + 0, V "k$b", V "k$e", V "nm" + 0, V "nm$b", V "nm$e", 6] ;;
   ("$a" ::= V "da" + 4 ;;
    ASSERT (V "da$b" <=? V "da" + 4 &&? V "da" + 4 + 4 <=? V "da$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "rbp" + 44 ;;
    ASSERT (V "rbp$b" <=? V "rbp" + 44 &&? V "rbp" + 44 + 4 <=? V "rbp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$a" ::= V "sa" + 4 ;;
    ASSERT (V "sa$b" <=? V "sa" + 4 &&? V "sa" + 4 + 4 <=? V "sa$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "rbp" + 48 ;;
    ASSERT (V "rbp$b" <=? V "rbp" + 48 &&? V "rbp" + 48 + 4 <=? V "rbp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("q" ::= V "rbp" + 264 ;;
    "q$b" ::= V "rbp$b" ;;
    "q$e" ::= V "rbp$e") ;;
   ("end" ::= V "rbp" + (264 + 312) ;;
    "end$b" ::= V "rbp$b" ;;
    "end$e" ::= V "rbp$e") ;;
   ("k" ::= G "dh_consts" + 0 ;;
    "k$b" ::= G "dh_consts$b" ;;
    "k$e" ::= G "dh_consts$e") ;;
   CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "k" + 0, V "k$b", V "k$e", 4] ;;
   ("q" ::= V "q" + 4 ;;
    "q$b" ::= V "q$b" ;;
    "q$e" ::= V "q$e") ;;
   IF (V "bc" !=? 0) (
     (("$a" ::= V "pty" + 0 ;;
       ASSERT (V "pty$b" <=? V "pty" + 0 &&? V "pty" + 0 + 4 <=? V "pty$e") ;;
       "ty" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "ty" >=? 2147483648) ("ty" ::= V "ty" - 4294967296)) ;;
     IF (V "ty" ==? 1) (
       (("$v" ::= 53 ;;
         "$a" ::= V "q" + 0 ;;
         ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 1 ;;
         "$a" ::= V "q" + 1 ;;
         ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "q" ::= V "q" + 2 ;;
        "q$b" ::= V "q$b" ;;
        "q$e" ::= V "q$e") ;;
       ("$v" ::= 2 ;;
        "$a" ::= V "q" + 0 ;;
        ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "q" ::= V "q" + 1 ;;
       "q$b" ::= V "q$b" ;;
       "q$e" ::= V "q$e") (
       (("$v" ::= 53 ;;
         "$a" ::= V "q" + 0 ;;
         ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 1 ;;
         "$a" ::= V "q" + 1 ;;
         ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "q" ::= V "q" + 2 ;;
        "q$b" ::= V "q$b" ;;
        "q$e" ::= V "q$e") ;;
       ("$v" ::= 5 ;;
        "$a" ::= V "q" + 0 ;;
        ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "q" ::= V "q" + 1 ;;
       "q$b" ::= V "q$b" ;;
       "q$e" ::= V "q$e") ;;
     ("$a" ::= V "s" + 416 ;;
      ASSERT (V "s$b" <=? V "s" + 416 &&? V "s" + 416 + 8 <=? V "s$e") ;;
      "fn" ::= A "mem" (V "$a") ;;
      "fn$b" ::= A "mbase" (V "$a") ;;
      "fn$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "fn" !=? 0) (
       CALL "strlen" [V "fn" + 0, V "fn$b", V "fn$e"] ;;
       WHEN (G "ret_strlen" >=? 128) FAIL ;;
       ("$a" ::= V "s" + 416 ;;
        ASSERT (V "s$b" <=? V "s" + 416 &&? V "s" + 416 + 8 <=? V "s$e") ;;
        "fn" ::= A "mem" (V "$a") ;;
        "fn$b" ::= A "mbase" (V "$a") ;;
        "fn$e" ::= A "mend" (V "$a")) ;;
       CALL "strlen" [V "fn" + 0, V "fn$b", V "fn$e"] ;;
       ("k" ::= V "rbp" + 136 ;;
        "k$b" ::= V "rbp$b" ;;
        "k$e" ::= V "rbp$e") ;;
       CALL "memcpy" [V "k" + 0, V "k$b", V "k$e", V "fn" + 0, V "fn$b", V "fn$e", G "ret_strlen" + 1]) ;;
     (("$v" ::= 54 ;;
       "$a" ::= V "q" + 0 ;;
       ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 4 ;;
       "$a" ::= V "q" + 1 ;;
       ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "q" ::= V "q" + 2 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     ("$a" ::= V "sa" + 4 ;;
      ASSERT (V "sa$b" <=? V "sa" + 4 &&? V "sa" + 4 + 4 <=? V "sa$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "q" + 0 ;;
      ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("q" ::= V "q" + 4 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     (("$v" ::= 1 ;;
       "$a" ::= V "q" + 0 ;;
       ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 4 ;;
       "$a" ::= V "q" + 1 ;;
       ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "q" ::= V "q" + 2 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     ("$a" ::= V "s" + 20 ;;
      ASSERT (V "s$b" <=? V "s" + 20 &&? V "s" + 20 + 4 <=? V "s$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "q" + 0 ;;
      ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("q" ::= V "q" + 4 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     (("$a" ::= V "s" + 132 ;;
       ASSERT (V "s$b" <=? V "s" + 132 &&? V "s" + 132 + 4 <=? V "s$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "c" >=? 2147483648) ("c" ::= V "c" - 4294967296)) ;;
     WHEN (V "c" ==? 0) (
       (("$v" ::= 3 ;;
         "$a" ::= V "q" + 0 ;;
         ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 4 ;;
         "$a" ::= V "q" + 1 ;;
         ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "q" ::= V "q" + 2 ;;
        "q$b" ::= V "q$b" ;;
        "q$e" ::= V "q$e") ;;
       ("$a" ::= V "sa" + 4 ;;
        ASSERT (V "sa$b" <=? V "sa" + 4 &&? V "sa" + 4 + 4 <=? V "sa$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$v" ::= V "x" ;;
        "$a" ::= V "q" + 0 ;;
        ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       ("q" ::= V "q" + 4 ;;
        "q$b" ::= V "q$b" ;;
        "q$e" ::= V "q$e") ;;
       (("$v" ::= 6 ;;
         "$a" ::= V "q" + 0 ;;
         ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 4 ;;
         "$a" ::= V "q" + 1 ;;
         ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "q" ::= V "q" + 2 ;;
        "q$b" ::= V "q$b" ;;
        "q$e" ::= V "q$e") ;;
       ("$a" ::= V "s" + 72 ;;
        ASSERT (V "s$b" <=? V "s" + 72 &&? V "s" + 72 + 4 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$v" ::= V "x" ;;
        "$a" ::= V "q" + 0 ;;
        ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       "q" ::= V "q" + 4 ;;
       "q$b" ::= V "q$b" ;;
       "q$e" ::= V "q$e") ;;
     (("$v" ::= 51 ;;
       "$a" ::= V "q" + 0 ;;
       ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 4 ;;
       "$a" ::= V "q" + 1 ;;
       ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "q" ::= V "q" + 2 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     "val" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 86400 255) 24) (BV.shl 32 (BV.band 32 86400 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 86400 16711680) 8) (BV.band 32 (BV.lshr 32 86400 24) 255)) ;;
     ("$v" ::= V "val" ;;
      "$a" ::= V "q" + 0 ;;
      ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 4 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("q" ::= V "q" + 4 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     ("$a" ::= V "s" + 96 ;;
      ASSERT (V "s$b" <=? V "s" + 96 &&? V "s" + 96 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" !=? 0) (
       ("nm" ::= V "s" + 96 ;;
        "nm$b" ::= V "s$b" ;;
        "nm$e" ::= V "s$e") ;;
       CALL "strlen" [V "nm" + 0, V "nm$b", V "nm$e"] ;;
       "val" ::= G "ret_strlen" ;;
       WHEN (V "val" >=? 2147483648) ("val" ::= V "val" - 4294967296) ;;
       WHEN (V "q" + V "val" + 2 <? V "end") (
         (("$v" ::= 12 ;;
           "$a" ::= V "q" + 0 ;;
           ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= V "val" ;;
           "$a" ::= V "q" + 1 ;;
           ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "q" ::= V "q" + 2 ;;
          "q$b" ::= V "q$b" ;;
          "q$e" ::= V "q$e") ;;
         CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "nm" + 0, V "nm$b", V "nm$e", V "val"] ;;
         "q" ::= V "q" + V "val" ;;
         "q$b" ::= V "q$b" ;;
         "q$e" ::= V "q$e")) ;;
     ("$a" ::= V "s" + 440 ;;
      ASSERT (V "s$b" <=? V "s" + 440 &&? V "s" + 440 + 8 <=? V "s$e") ;;
      "nm" ::= A "mem" (V "$a") ;;
      "nm$b" ::= A "mbase" (V "$a") ;;
      "nm$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "nm" !=? 0) (
       CALL "strlen" [V "nm" + 0, V "nm$b", V "nm$e"] ;;
       "val" ::= G "ret_strlen" ;;
       WHEN (V "val" >=? 2147483648) ("val" ::= V "val" - 4294967296) ;;
       WHEN (V "q" + V "val" + 2 <? V "end") (
         (("$v" ::= 15 ;;
           "$a" ::= V "q" + 0 ;;
           ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= V "val" ;;
           "$a" ::= V "q" + 1 ;;
           ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "q" ::= V "q" + 2 ;;
          "q$b" ::= V "q$b" ;;
          "q$e" ::= V "q$e") ;;
         CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "nm" + 0, V "nm$b", V "nm$e", V "val"] ;;
         "q" ::= V "q" + V "val" ;;
         "q$b" ::= V "q$b" ;;
         "q$e" ::= V "q$e")) ;;
     ("$a" ::= V "s" + 5120 ;;
      ASSERT (V "s$b" <=? V "s" + 5120 &&? V "s" + 5120 + 8 <=? V "s$e") ;;
      "nm" ::= A "mem" (V "$a") ;;
      "nm$b" ::= A "mbase" (V "$a") ;;
      "nm$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "nm" !=? 0) (
       CALL "strlen" [V "nm" + 0, V "nm$b", V "nm$e"] ;;
       "val" ::= G "ret_strlen" ;;
       WHEN (V "val" >=? 2147483648) ("val" ::= V "val" - 4294967296) ;;
       WHEN (V "q" + V "val" + 2 <? V "end") (
         (("$v" ::= 66 ;;
           "$a" ::= V "q" + 0 ;;
           ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= V "val" ;;
           "$a" ::= V "q" + 1 ;;
           ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "q" ::= V "q" + 2 ;;
          "q$b" ::= V "q$b" ;;
          "q$e" ::= V "q$e") ;;
         CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "nm" + 0, V "nm$b", V "nm$e", V "val"] ;;
         "q" ::= V "q" + V "val" ;;
         "q$b" ::= V "q$b" ;;
         "q$e" ::= V "q$e")) ;;
     ("$a" ::= V "s" + 432 ;;
      ASSERT (V "s$b" <=? V "s" + 432 &&? V "s" + 432 + 8 <=? V "s$e") ;;
      "nm" ::= A "mem" (V "$a") ;;
      "nm$b" ::= A "mbase" (V "$a") ;;
      "nm$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "nm" !=? 0) (
       (("$a" ::= V "s" + 424 ;;
         ASSERT (V "s$b" <=? V "s" + 424 &&? V "s" + 424 + 4 <=? V "s$e") ;;
         "val" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "val" >=? 2147483648) ("val" ::= V "val" - 4294967296)) ;;
       WHEN (V "q" + V "val" <? V "end") (
         CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "nm" + 0, V "nm$b", V "nm$e", V "val"] ;;
         "q" ::= V "q" + V "val" ;;
         "q$b" ::= V "q$b" ;;
         "q$e" ::= V "q$e")) ;;
     ("$a" ::= V "s" + 416 ;;
      ASSERT (V "s$b" <=? V "s" + 416 &&? V "s" + 416 + 8 <=? V "s$e") ;;
      "fn" ::= A "mem" (V "$a") ;;
      "fn$b" ::= A "mbase" (V "$a") ;;
      "fn$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "fn" !=? 0) (
       ("k" ::= G "dh_consts" + 4 ;;
        "k$b" ::= G "dh_consts$b" ;;
        "k$e" ::= G "dh_consts$e") ;;
       CALL "starts_with" [V "fn" + 0, V "fn$b", V "fn$e", V "k" + 0, V "k$b", V "k$e"] ;;
       WHEN (G "ret_starts_with" !=? 0) (
         "val" ::= 10 ;;
         WHEN (V "q" + V "val" + 2 <? V "end") (
           (("$v" ::= 60 ;;
             "$a" ::= V "q" + 0 ;;
             ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= V "val" ;;
             "$a" ::= V "q" + 1 ;;
             ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "q" ::= V "q" + 2 ;;
            "q$b" ::= V "q$b" ;;
            "q$e" ::= V "q$e") ;;
           ("k" ::= G "dh_consts" + 12 ;;
            "k$b" ::= G "dh_consts$b" ;;
            "k$e" ::= G "dh_consts$e") ;;
           CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "k" + 0, V "k$b", V "k$e", V "val"] ;;
           "q" ::= V "q" + V "val" ;;
           "q$b" ::= V "q$b" ;;
           "q$e" ::= V "q$e")))) (
     (("$v" ::= 53 ;;
       "$a" ::= V "q" + 0 ;;
       ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 1 ;;
       "$a" ::= V "q" + 1 ;;
       ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "q" ::= V "q" + 2 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     ("$v" ::= 6 ;;
      "$a" ::= V "q" + 0 ;;
      ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("q" ::= V "q" + 1 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     (("$v" ::= 56 ;;
       "$a" ::= V "q" + 0 ;;
       ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 31 ;;
       "$a" ::= V "q" + 1 ;;
       ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "q" ::= V "q" + 2 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
     ("k" ::= G "dh_consts" + 22 ;;
      "k$b" ::= G "dh_consts$b" ;;
      "k$e" ::= G "dh_consts$e") ;;
     CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "k" + 0, V "k$b", V "k$e", 31] ;;
     "q" ::= V "q" + 31 ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
   WHEN (V "end" <=? V "q") FAIL ;;
   ("$v" ::= 255 ;;
    "$a" ::= V "q" + 0 ;;
    ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("q" ::= V "q" + 1 ;;
    "q$b" ::= V "q$b" ;;
    "q$e" ::= V "q$e") ;;
   ("$v" ::= 4294967295 ;;
    "$a" ::= V "da" + 4 ;;
    ASSERT (V "da$b" <=? V "da" + 4 &&? V "da" + 4 + 4 <=? V "da$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   WHEN (V "end" <? V "q") FAIL ;;
   ("$v" ::= 264 + (V "end" - (V "rbp" + 264)) - 20 - 8 ;;
    "$a" ::= V "m" + 56 ;;
    ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "dgram_out" [0, 0, 0, V "m" + 0, V "m$b", V "m$e", V "sa" + 0, V "sa$b", V "sa$e", V "da" + 0, V "da$b", V "da$e", 16]) ;;
  G "stk_top" ::= V "$sp"

def scan_fieldsBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "pty" + 0 ;;
   ASSERT (V "pty$b" <=? V "pty" + 0 &&? V "pty" + 0 + 4 <=? V "pty$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "preq" + 0 ;;
   ASSERT (V "preq$b" <=? V "preq" + 0 &&? V "preq" + 0 + 4 <=? V "preq$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("p" ::= V "bp" + 264 ;;
   "p$b" ::= V "bp$b" ;;
   "p$e" ::= V "bp$e") ;;
  ("k" ::= G "dh_consts" + 0 ;;
   "k$b" ::= G "dh_consts$b" ;;
   "k$e" ::= G "dh_consts$e") ;;
  CALL "memcmp" [V "p" + 0, V "p$b", V "p$e", V "k" + 0, V "k$b", V "k$e", 4] ;;
  WHEN (G "ret_memcmp" !=? 0) RET ;;
  ("p" ::= V "p" + 4 ;;
   "p$b" ::= V "p$b" ;;
   "p$e" ::= V "p$e") ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "p" <? V "stop") (
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "tag" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "tag" ==? 0) (
      "p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") (
      IF (V "tag" ==? 255) (
        "go" ::= 0) (
        ("p" ::= V "p" + 1 ;;
         "p$b" ::= V "p$b" ;;
         "p$e" ::= V "p$e") ;;
        IF (V "stop" <=? V "p") (
          "go" ::= 0) (
          ("$a" ::= V "p" + 0 ;;
           ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
           "len" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("p" ::= V "p" + 1 ;;
           "p$b" ::= V "p$b" ;;
           "p$e" ::= V "p$e") ;;
          IF (V "stop" <? V "p" + V "len") (
            "go" ::= 0) (
            IF (V "tag" ==? 53) (
              WHEN (V "len" >=? 1) (
                ("$a" ::= V "p" + 0 ;;
                 ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
                 "x" ::= A "mem" (V "$a") + 256 * 0) ;;
                "$v" ::= V "x" ;;
                "$a" ::= V "pty" + 0 ;;
                ASSERT (V "pty$b" <=? V "pty" + 0 &&? V "pty" + 0 + 4 <=? V "pty$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                SKIP)) (
              WHEN (V "tag" ==? 50) (
                WHEN (V "len" >=? 4) (
                  CALL "memcpy" [V "preq" + 0, V "preq$b", V "preq$e", V "p" + 0, V "p$b", V "p$e", 4]))) ;;
            "p" ::= V "p" + V "len" ;;
            "p$b" ::= V "p$b" ;;
            "p$e" ::= V "p$e"))))) ;;
  (("$a" ::= V "pty" + 0 ;;
    ASSERT (V "pty$b" <=? V "pty" + 0 &&? V "pty" + 0 + 4 <=? V "pty$e") ;;
    "ty" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ty" >=? 2147483648) ("ty" ::= V "ty" - 4294967296)) ;;
  WHEN (V "ty" ==? 3) (
    ("$a" ::= V "preq" + 0 ;;
     ASSERT (V "preq$b" <=? V "preq" + 0 &&? V "preq" + 0 + 4 <=? V "preq$e") ;;
     "ra" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "ra" ==? 0) (
      ("$a" ::= V "bp" + 40 ;;
       ASSERT (V "bp$b" <=? V "bp" + 40 &&? V "bp" + 40 + 4 <=? V "bp$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "x" !=? 0) (
        ("k" ::= V "bp" + 40 ;;
         "k$b" ::= V "bp$b" ;;
         "k$e" ::= V "bp$e") ;;
        CALL "memcpy" [V "preq" + 0, V "preq$b", V "preq$e", V "k" + 0, V "k$b", V "k$e", 4])))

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

def lease_askBody : Cmd :=
  ("$a" ::= V "pa" + 0 ;;
   ASSERT (V "pa$b" <=? V "pa" + 0 &&? V "pa" + 0 + 4 <=? V "pa$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "ra" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 255) 24) (BV.shl 32 (BV.band 32 (V "x") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "x") 16711680) 8) (BV.band 32 (BV.lshr 32 (V "x") 24) 255)) ;;
  ("$a" ::= V "s" + 68 ;;
   ASSERT (V "s$b" <=? V "s" + 68 &&? V "s" + 68 + 4 <=? V "s$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "da" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 255) 24) (BV.shl 32 (BV.band 32 (V "x") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "x") 16711680) 8) (BV.band 32 (BV.lshr 32 (V "x") 24) 255)) ;;
  WHEN (V "da" <=? V "ra" &&? V "ra" <? BV.add 32 (V "da") 16) (
    ("bc" ::= V "s" + (282 + 8 * (V "ra" - V "da")) ;;
     "bc$b" ::= V "s$b" ;;
     "bc$e" ::= V "s$e") ;;
    ("$a" ::= V "bc" + 0 ;;
     ASSERT (V "bc$b" <=? V "bc" + 0 &&? V "bc" + 0 + 2 <=? V "bc$e") ;;
     "al" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (V "al" ==? 0) (
      "ok" ::= 1) (
      ("k" ::= V "bc" + 2 ;;
       "k$b" ::= V "bc$b" ;;
       "k$e" ::= V "bc$e") ;;
      CALL "memcmp" [V "hw" + 0, V "hw$b", V "hw$e", V "k" + 0, V "k$b", V "k$e", 6] ;;
      IF (G "ret_memcmp" ==? 0) ("ok" ::= 1) ("ok" ::= 0)) ;;
    WHEN (V "ok" ==? 1) (
      ("$v" ::= 1 ;;
       "$a" ::= V "bc" + 0 ;;
       ASSERT (V "bc$b" <=? V "bc" + 0 &&? V "bc" + 0 + 2 <=? V "bc$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      (G "ret_lease_ask" ::= V "bc" + 0 ;;
       G "ret_lease_ask$b" ::= V "bc$b" ;;
       G "ret_lease_ask$e" ::= V "bc$e") ;;
      RET)) ;;
  G "ret_lease_ask" ::= 0 ;;
  G "ret_lease_ask$b" ::= 0 ;;
  G "ret_lease_ask$e" ::= 0

def lease_findBody : Cmd :=
  "i" ::= 0 ;;
  "found" ::= 0 ;;
  WHILE (V "found" ==? 0 &&? V "i" <? 16) (
    ("k" ::= V "s" + (282 + 8 * V "i" + 2) ;;
     "k$b" ::= V "s$b" ;;
     "k$e" ::= V "s$e") ;;
    CALL "memcmp" [V "hw" + 0, V "hw$b", V "hw$e", V "k" + 0, V "k$b", V "k$e", 6] ;;
    IF (G "ret_memcmp" ==? 0) ("found" ::= 1) ("i" ::= V "i" + 1)) ;;
  WHEN (V "found" ==? 0) (
    (G "ret_lease_find" ::= 0 ;;
     G "ret_lease_find$b" ::= 0 ;;
     G "ret_lease_find$e" ::= 0) ;;
    RET) ;;
  ("bc" ::= V "s" + (282 + 8 * V "i") ;;
   "bc$b" ::= V "s$b" ;;
   "bc$e" ::= V "s$e") ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "bc" + 0 ;;
   ASSERT (V "bc$b" <=? V "bc" + 0 &&? V "bc" + 0 + 2 <=? V "bc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "s" + 68 ;;
   ASSERT (V "s$b" <=? V "s" + 68 &&? V "s" + 68 + 4 <=? V "s$e") ;;
   "st" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= BV.add 32 (V "st") (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "i") 255) 24) (BV.shl 32 (BV.band 32 (V "i") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "i") 16711680) 8) (BV.band 32 (BV.lshr 32 (V "i") 24) 255))) ;;
   "$a" ::= V "pa" + 0 ;;
   ASSERT (V "pa$b" <=? V "pa" + 0 &&? V "pa" + 0 + 4 <=? V "pa$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (G "ret_lease_find" ::= V "bc" + 0 ;;
   G "ret_lease_find$b" ::= V "bc$b" ;;
   G "ret_lease_find$e" ::= V "bc$e") ;;
  RET

def lease_anyBody : Cmd :=
  "i" ::= 0 ;;
  "found" ::= 0 ;;
  WHILE (V "found" ==? 0 &&? V "i" <? 16) (
    ("bc" ::= V "s" + (282 + 8 * V "i") ;;
     "bc$b" ::= V "s$b" ;;
     "bc$e" ::= V "s$e") ;;
    ("$a" ::= V "bc" + 0 ;;
     ASSERT (V "bc$b" <=? V "bc" + 0 &&? V "bc" + 0 + 2 <=? V "bc$e") ;;
     "al" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (V "al" ==? 0) (
      "found" ::= 1) (
      ("k" ::= V "bc" + 2 ;;
       "k$b" ::= V "bc$b" ;;
       "k$e" ::= V "bc$e") ;;
      CALL "memcmp" [V "hw" + 0, V "hw$b", V "hw$e", V "k" + 0, V "k$b", V "k$e", 6] ;;
      IF (G "ret_memcmp" ==? 0) ("found" ::= 1) ("i" ::= V "i" + 1))) ;;
  WHEN (V "found" ==? 0) (
    (G "ret_lease_any" ::= 0 ;;
     G "ret_lease_any$b" ::= 0 ;;
     G "ret_lease_any$e" ::= 0) ;;
    RET) ;;
  ("bc" ::= V "s" + (282 + 8 * V "i") ;;
   "bc$b" ::= V "s$b" ;;
   "bc$e" ::= V "s$e") ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "bc" + 0 ;;
   ASSERT (V "bc$b" <=? V "bc" + 0 &&? V "bc" + 0 + 2 <=? V "bc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "s" + 68 ;;
   ASSERT (V "s$b" <=? V "s" + 68 &&? V "s" + 68 + 4 <=? V "s$e") ;;
   "st" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= BV.add 32 (V "st") (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "i") 255) 24) (BV.shl 32 (BV.band 32 (V "i") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "i") 16711680) 8) (BV.band 32 (BV.lshr 32 (V "i") 24) 255))) ;;
   "$a" ::= V "pa" + 0 ;;
   ASSERT (V "pa$b" <=? V "pa" + 0 &&? V "pa" + 0 + 4 <=? V "pa$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (G "ret_lease_any" ::= V "bc" + 0 ;;
   G "ret_lease_any$b" ::= V "bc$b" ;;
   G "ret_lease_any$e" ::= V "bc$e") ;;
  RET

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

def starts_withBody : Cmd :=
  "i" ::= 0 ;;
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "b" !=? 0) (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "a" !=? V "b") (
      G "ret_starts_with" ::= 0 ;;
      RET) ;;
    "i" ::= V "i" + 1 ;;
    "$a" ::= V "p" + V "i" ;;
    ASSERT (V "p$b" <=? V "p" + V "i" &&? V "p" + V "i" + 1 <=? V "p$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_starts_with" ::= 1 ;;
  RET

def dgram_outBody : Cmd :=
  WHEN (G "h_nrep" <? 6) (
    "r" ::= 48 * G "h_nrep" ;;
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
    ("$v" ::= V "x" ;;
     "$a" ::= G "h_lg" + V "r" ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + V "r" &&? G "h_lg" + V "r" + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$a" ::= V "m" + 48 ;;
     ASSERT (V "m$b" <=? V "m" + 48 &&? V "m" + 48 + 8 <=? V "m$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    (("$a" ::= V "m" + 56 ;;
      ASSERT (V "m$b" <=? V "m" + 56 &&? V "m" + 56 + 4 <=? V "m$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296)) ;;
    CALL "digest" [V "d" + 0, V "d$b", V "d$e", V "x"] ;;
    ("$v" ::= G "ret_digest" ;;
     "$a" ::= G "h_lg" + (V "r" + 8) ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + (V "r" + 8) &&? G "h_lg" + (V "r" + 8) + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$a" ::= V "sa" + 4 ;;
     ASSERT (V "sa$b" <=? V "sa" + 4 &&? V "sa" + 4 + 4 <=? V "sa$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$v" ::= V "x" ;;
     "$a" ::= G "h_lg" + (V "r" + 16) ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + (V "r" + 16) &&? G "h_lg" + (V "r" + 16) + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$a" ::= V "sa" + 2 ;;
     ASSERT (V "sa$b" <=? V "sa" + 2 &&? V "sa" + 2 + 2 <=? V "sa$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= V "x" ;;
     "$a" ::= G "h_lg" + (V "r" + 24) ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + (V "r" + 24) &&? G "h_lg" + (V "r" + 24) + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$a" ::= V "da" + 4 ;;
     ASSERT (V "da$b" <=? V "da" + 4 &&? V "da" + 4 + 4 <=? V "da$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$v" ::= V "x" ;;
     "$a" ::= G "h_lg" + (V "r" + 32) ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + (V "r" + 32) &&? G "h_lg" + (V "r" + 32) + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$a" ::= V "da" + 2 ;;
     ASSERT (V "da$b" <=? V "da" + 2 &&? V "da" + 2 + 2 <=? V "da$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "$v" ::= V "x" ;;
    "$a" ::= G "h_lg" + (V "r" + 40) ;;
    ASSERT (G "h_lg$b" <=? G "h_lg" + (V "r" + 40) &&? G "h_lg" + (V "r" + 40) + 8 <=? G "h_lg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  G "h_nrep" ::= G "h_nrep" + 1 ;;
  CALL "pb_put" [V "m" + 0, V "m$b", V "m$e"] ;;
  G "ret_dgram_out" ::= 0 ;;
  RET

def digestBody : Cmd :=
  "h" ::= 7 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "p" + V "i" ;;
     ASSERT (V "p$b" <=? V "p" + V "i" &&? V "p" + V "i" + 1 <=? V "p$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "h" ::= BV.add 32 (BV.mul 32 (V "h") 31) (V "x") ;;
    "i" ::= V "i" + 1) ;;
  G "ret_digest" ::= V "h" ;;
  RET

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

/-- The address-lease server (`boot_input` of the library code). The
harness configures the context from the bits of `in[0]` (restricted, a boot
file name, plain or a web URL, a client host name, a domain name, a search
list of `in[1]` bytes, the server disabled), then makes up to 6 requests
from the records of the rest of the input: operation, identifier and last
hardware byte, last byte of the client address (0: none), option length and
the options, behind a zeroed base part. Its datagram output logs the
length, a digest, and the source and destination of each answer (the first
6) and releases it; then the answer count and digests of the lease and
neighbour tables are logged. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_pb_get" : GVar), ("ret_pb_get$b" : GVar), ("ret_pb_get$e" : GVar), ("ret_g_alloc" : GVar), ("ret_g_alloc$b" : GVar), ("ret_g_alloc$e" : GVar), ("ret_ring_del" : GVar), ("ret_ring_ins" : GVar), ("ret_boot_input" : GVar), ("ret_pb_at_least" : GVar), ("ret_pb_at_least$b" : GVar), ("ret_pb_at_least$e" : GVar), ("ret_pb_end" : GVar), ("ret_pb_end$b" : GVar), ("ret_pb_end$e" : GVar), ("ret_boot_answer" : GVar), ("ret_scan_fields" : GVar), ("ret_pb_grow" : GVar), ("ret_g_resize" : GVar), ("ret_g_resize$b" : GVar), ("ret_g_resize$e" : GVar), ("ret_lease_ask" : GVar), ("ret_lease_ask$b" : GVar), ("ret_lease_ask$e" : GVar), ("ret_lease_find" : GVar), ("ret_lease_find$b" : GVar), ("ret_lease_find$e" : GVar), ("ret_lease_any" : GVar), ("ret_lease_any$b" : GVar), ("ret_lease_any$e" : GVar), ("ret_nb_learn" : GVar), ("ret_starts_with" : GVar), ("ret_dgram_out" : GVar), ("ret_digest" : GVar), ("ret_pb_put" : GVar), ("h_kind" : GVar), ("h_nrep" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar), ("dh_consts" : GVar), ("dh_consts$b" : GVar), ("dh_consts$e" : GVar)]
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
    (("main", proc [] [("a" : Var), ("i" : Var), ("pos" : Var), ("len" : Var), ("k" : Var), ("x" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("$a" : Var), ("$v" : Var)] mainBody) : PName × Proc),
    (("pb_get", proc ["s", "s$b", "s$e"] [("fl" : Var), ("mtu" : Var), ("na" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("f" : Var), ("f$b" : Var), ("f$e" : Var), ("u" : Var), ("u$b" : Var), ("u$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("$a" : Var), ("$v" : Var)] pb_getBody) : PName × Proc),
    (("g_alloc", proc ["sz"] ["r", "r$b", "r$e", "$a", "$v"] g_allocBody) : PName × Proc),
    (("ring_del", proc ["e", "e$b", "e$e"] ["x", "x$b", "x$e", "y", "y$b", "y$e", "z", "z$b", "z$e", "$a", "$v"] ring_delBody) : PName × Proc),
    (("ring_ins", proc ["e", "e$b", "e$e", "h", "h$b", "h$e"] ["x", "x$b", "x$e", "$a", "$v"] ring_insBody) : PName × Proc),
    (("boot_input", proc ["m", "m$b", "m$e"] ["x", "op", "bp", "bp$b", "bp$e", "s", "s$b", "s$e", "$a", "$v"] boot_inputBody) : PName × Proc),
    (("pb_at_least", proc ["m", "m$b", "m$e", "len"] ["l", "d", "d$b", "d$e", "$a", "$v"] pb_at_leastBody) : PName × Proc),
    (("pb_end", proc ["m", "m$b", "m$e"] ["l", "d", "d$b", "d$e", "$a", "$v"] pb_endBody) : PName × Proc),
    (("boot_answer", proc ["s", "s$b", "s$e", "bp", "bp$b", "bp$e", "stop", "stop$b", "stop$e"] [("ty" : Var), ("ra" : Var), ("x" : Var), ("val" : Var), ("cpy" : Var), ("nn" : Var), ("c" : Var), ("bc" : Var), ("bc$b" : Var), ("bc$e" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("rbp" : Var), ("rbp$b" : Var), ("rbp$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("end" : Var), ("end$b" : Var), ("end$e" : Var), ("sa" : Var), ("sa$b" : Var), ("sa$e" : Var), ("da" : Var), ("da$b" : Var), ("da$e" : Var), ("pty" : Var), ("pty$b" : Var), ("pty$e" : Var), ("rq" : Var), ("rq$b" : Var), ("rq$e" : Var), ("eth" : Var), ("eth$b" : Var), ("eth$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("k" : Var), ("k$b" : Var), ("k$e" : Var), ("fn" : Var), ("fn$b" : Var), ("fn$e" : Var), ("nm" : Var), ("nm$b" : Var), ("nm$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] boot_answerBody) : PName × Proc),
    (("scan_fields", proc ["bp", "bp$b", "bp$e", "stop", "stop$b", "stop$e", "pty", "pty$b", "pty$e", "preq", "preq$b", "preq$e"] ["tag", "len", "go", "x", "ty", "ra", "p", "p$b", "p$e", "k", "k$b", "k$e", "$a", "$v"] scan_fieldsBody) : PName × Proc),
    (("pb_grow", proc ["m", "m$b", "m$e", "size"] ["f", "sz", "room", "gap", "k", "e", "e$b", "e$e", "d", "d$b", "d$e", "t", "t$b", "t$e", "$a", "$v"] pb_growBody) : PName × Proc),
    (("g_resize", proc ["p", "p$b", "p$e", "sz"] ["r", "r$b", "r$e", "$a", "$v"] g_resizeBody) : PName × Proc),
    (("lease_ask", proc ["s", "s$b", "s$e", "pa", "pa$b", "pa$e", "hw", "hw$b", "hw$e"] ["x", "ra", "da", "al", "ok", "bc", "bc$b", "bc$e", "k", "k$b", "k$e", "$a", "$v"] lease_askBody) : PName × Proc),
    (("lease_find", proc ["s", "s$b", "s$e", "pa", "pa$b", "pa$e", "hw", "hw$b", "hw$e"] ["i", "found", "st", "bc", "bc$b", "bc$e", "k", "k$b", "k$e", "$a", "$v"] lease_findBody) : PName × Proc),
    (("lease_any", proc ["s", "s$b", "s$e", "pa", "pa$b", "pa$e", "hw", "hw$b", "hw$e"] ["i", "al", "found", "st", "bc", "bc$b", "bc$e", "k", "k$b", "k$e", "$a", "$v"] lease_anyBody) : PName × Proc),
    (("nb_learn", proc ["s", "s$b", "s$e", "ip", "hw", "hw$b", "hw$e"] [("mk" : Var), ("na" : Var), ("bc" : Var), ("i" : Var), ("x" : Var), ("nv" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("r" : Var), ("r$b" : Var), ("r$e" : Var), ("es" : Var), ("es$b" : Var), ("es$e" : Var), ("as" : Var), ("as$b" : Var), ("as$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] nb_learnBody) : PName × Proc),
    (("starts_with", proc ["s", "s$b", "s$e", "p", "p$b", "p$e"] ["i", "a", "b", "$a", "$v"] starts_withBody) : PName × Proc),
    (("dgram_out", proc ["so", "so$b", "so$e", "m", "m$b", "m$e", "sa", "sa$b", "sa$e", "da", "da$b", "da$e", "tos"] ["r", "x", "d", "d$b", "d$e", "$a", "$v"] dgram_outBody) : PName × Proc),
    (("digest", proc ["p", "p$b", "p$e", "k"] ["h", "i", "x", "$a", "$v"] digestBody) : PName × Proc),
    (("pb_put", proc ["m", "m$b", "m$e"] ["f", "na", "e", "e$b", "e$e", "c", "c$b", "c$e", "fq", "fq$b", "fq$e", "$a", "$v"] pb_putBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T8567
