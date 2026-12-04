/-
  memsafe benchmark `memsafe_8663`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8663Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8663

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
    (CALL "galloc" [240] ;;
     (G "mgmt_table" ::= G "ret_galloc" + 0 ;;
      G "mgmt_table$b" ::= G "ret_galloc$b" ;;
      G "mgmt_table$e" ::= G "ret_galloc$e") ;;
     ("$v" ::= 128 ;;
      "$a" ::= G "mgmt_table" + 0 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 0 &&? G "mgmt_table" + 0 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 4 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 4 &&? G "mgmt_table" + 4 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 129 ;;
      "$a" ::= G "mgmt_table" + 8 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 8 &&? G "mgmt_table" + 8 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 12 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 12 &&? G "mgmt_table" + 12 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 130 ;;
      "$a" ::= G "mgmt_table" + 16 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 16 &&? G "mgmt_table" + 16 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 20 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 20 &&? G "mgmt_table" + 20 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 131 ;;
      "$a" ::= G "mgmt_table" + 24 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 24 &&? G "mgmt_table" + 24 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 28 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 28 &&? G "mgmt_table" + 28 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 132 ;;
      "$a" ::= G "mgmt_table" + 32 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 32 &&? G "mgmt_table" + 32 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 36 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 36 &&? G "mgmt_table" + 36 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 133 ;;
      "$a" ::= G "mgmt_table" + 40 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 40 &&? G "mgmt_table" + 40 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 44 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 44 &&? G "mgmt_table" + 44 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 134 ;;
      "$a" ::= G "mgmt_table" + 48 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 48 &&? G "mgmt_table" + 48 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 52 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 52 &&? G "mgmt_table" + 52 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 135 ;;
      "$a" ::= G "mgmt_table" + 56 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 56 &&? G "mgmt_table" + 56 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 60 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 60 &&? G "mgmt_table" + 60 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 136 ;;
      "$a" ::= G "mgmt_table" + 64 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 64 &&? G "mgmt_table" + 64 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 68 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 68 &&? G "mgmt_table" + 68 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 137 ;;
      "$a" ::= G "mgmt_table" + 72 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 72 &&? G "mgmt_table" + 72 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 76 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 76 &&? G "mgmt_table" + 76 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 138 ;;
      "$a" ::= G "mgmt_table" + 80 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 80 &&? G "mgmt_table" + 80 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 16 ;;
      "$a" ::= G "mgmt_table" + 84 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 84 &&? G "mgmt_table" + 84 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 139 ;;
      "$a" ::= G "mgmt_table" + 88 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 88 &&? G "mgmt_table" + 88 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 92 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 92 &&? G "mgmt_table" + 92 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 140 ;;
      "$a" ::= G "mgmt_table" + 96 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 96 &&? G "mgmt_table" + 96 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 100 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 100 &&? G "mgmt_table" + 100 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 141 ;;
      "$a" ::= G "mgmt_table" + 104 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 104 &&? G "mgmt_table" + 104 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 108 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 108 &&? G "mgmt_table" + 108 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 142 ;;
      "$a" ::= G "mgmt_table" + 112 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 112 &&? G "mgmt_table" + 112 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 116 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 116 &&? G "mgmt_table" + 116 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 144 ;;
      "$a" ::= G "mgmt_table" + 120 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 120 &&? G "mgmt_table" + 120 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 124 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 124 &&? G "mgmt_table" + 124 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 145 ;;
      "$a" ::= G "mgmt_table" + 128 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 128 &&? G "mgmt_table" + 128 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 132 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 132 &&? G "mgmt_table" + 132 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 146 ;;
      "$a" ::= G "mgmt_table" + 136 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 136 &&? G "mgmt_table" + 136 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 140 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 140 &&? G "mgmt_table" + 140 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 147 ;;
      "$a" ::= G "mgmt_table" + 144 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 144 &&? G "mgmt_table" + 144 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 148 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 148 &&? G "mgmt_table" + 148 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 148 ;;
      "$a" ::= G "mgmt_table" + 152 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 152 &&? G "mgmt_table" + 152 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 4 ;;
      "$a" ::= G "mgmt_table" + 156 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 156 &&? G "mgmt_table" + 156 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 149 ;;
      "$a" ::= G "mgmt_table" + 160 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 160 &&? G "mgmt_table" + 160 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 40 ;;
      "$a" ::= G "mgmt_table" + 164 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 164 &&? G "mgmt_table" + 164 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 150 ;;
      "$a" ::= G "mgmt_table" + 168 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 168 &&? G "mgmt_table" + 168 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 32 ;;
      "$a" ::= G "mgmt_table" + 172 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 172 &&? G "mgmt_table" + 172 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 151 ;;
      "$a" ::= G "mgmt_table" + 176 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 176 &&? G "mgmt_table" + 176 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 40 ;;
      "$a" ::= G "mgmt_table" + 180 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 180 &&? G "mgmt_table" + 180 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 152 ;;
      "$a" ::= G "mgmt_table" + 184 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 184 &&? G "mgmt_table" + 184 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 172 ;;
      "$a" ::= G "mgmt_table" + 188 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 188 &&? G "mgmt_table" + 188 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 153 ;;
      "$a" ::= G "mgmt_table" + 192 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 192 &&? G "mgmt_table" + 192 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 172 ;;
      "$a" ::= G "mgmt_table" + 196 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 196 &&? G "mgmt_table" + 196 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 154 ;;
      "$a" ::= G "mgmt_table" + 200 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 200 &&? G "mgmt_table" + 200 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 172 ;;
      "$a" ::= G "mgmt_table" + 204 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 204 &&? G "mgmt_table" + 204 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 155 ;;
      "$a" ::= G "mgmt_table" + 208 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 208 &&? G "mgmt_table" + 208 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 8 ;;
      "$a" ::= G "mgmt_table" + 212 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 212 &&? G "mgmt_table" + 212 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 208 ;;
      "$a" ::= G "mgmt_table" + 216 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 216 &&? G "mgmt_table" + 216 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "mgmt_table" + 220 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 220 &&? G "mgmt_table" + 220 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 209 ;;
      "$a" ::= G "mgmt_table" + 224 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 224 &&? G "mgmt_table" + 224 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "mgmt_table" + 228 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 228 &&? G "mgmt_table" + 228 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= 210 ;;
      "$a" ::= G "mgmt_table" + 232 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 232 &&? G "mgmt_table" + 232 + 1 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 20 ;;
      "$a" ::= G "mgmt_table" + 236 ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 236 &&? G "mgmt_table" + 236 + 4 <=? G "mgmt_table$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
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
    CALL "calloc" [9, 8] ;;
    (G "h_lg" ::= G "ret_calloc" + 0 ;;
     G "h_lg$b" ::= G "ret_calloc$b" ;;
     G "h_lg$e" ::= G "ret_calloc$e") ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "a" % 4 ==? 0) (
      "$v" ::= 0 ;;
      "$a" ::= V "s" + 156 ;;
      ASSERT (V "s$b" <=? V "s" + 156 &&? V "s" + 156 + 4 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) (
      IF (V "a" % 4 ==? 1) (
        "$v" ::= 33049 ;;
        "$a" ::= V "s" + 156 ;;
        ASSERT (V "s$b" <=? V "s" + 156 &&? V "s" + 156 + 4 <=? V "s$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) (
        IF (V "a" % 4 ==? 2) (
          "$v" ::= 4413 ;;
          "$a" ::= V "s" + 156 ;;
          ASSERT (V "s$b" <=? V "s" + 156 &&? V "s" + 156 + 4 <=? V "s$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) (
          "$v" ::= 343 ;;
          "$a" ::= V "s" + 156 ;;
          ASSERT (V "s$b" <=? V "s" + 156 &&? V "s" + 156 + 4 <=? V "s$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP))) ;;
    WHEN (BV.band 8 (V "a") 4 !=? 0) (
      ("$v" ::= 2 ;;
       "$a" ::= V "s" + 160 ;;
       ASSERT (V "s$b" <=? V "s" + 160 &&? V "s" + 160 + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= G "$in" + 1 ;;
       ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "$v" ::= V "x" ;;
      "$a" ::= V "s" + (160 + 5) ;;
      ASSERT (V "s$b" <=? V "s" + (160 + 5) &&? V "s" + (160 + 5) + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "pos" ::= 2 ;;
    "k" ::= 0 ;;
    WHILE (V "pos" + 1 <=? G "$n" &&? V "k" <? 4) (
      ("$a" ::= G "$in" + V "pos" ;;
       ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
       "len" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (G "$n" - V "pos" - 1 <? V "len") ("len" ::= G "$n" - V "pos" - 1) ;;
      IF (V "len" !=? 0) (CALL "malloc" [V "len"]) (CALL "malloc" [1]) ;;
      ("f" ::= G "ret_malloc" + 0 ;;
       "f$b" ::= G "ret_malloc$b" ;;
       "f$e" ::= G "ret_malloc$e") ;;
      ("y" ::= G "$in" + (V "pos" + 1) ;;
       "y$b" ::= G "$in$b" ;;
       "y$e" ::= G "$in$e") ;;
      CALL "memcpy" [V "f" + 0, V "f$b", V "f$e", V "y" + 0, V "y$b", V "y$e", V "len"] ;;
      CALL "mgmt_input" [V "s" + 0, V "s$b", V "s$e", V "f" + 0, V "f$b", V "f$e", V "len"] ;;
      CALL "free" [V "f" + 0, V "f$b", V "f$e"] ;;
      "pos" ::= V "pos" + 1 + V "len" ;;
      "k" ::= V "k" + 1) ;;
    "$v" ::= G "h_nrep" ;;
    "$a" ::= G "h_lg" + 64 ;;
    ASSERT (G "h_lg$b" <=? G "h_lg" + 64 &&? G "h_lg" + 64 + 8 <=? G "h_lg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP)

def mgmt_inputBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("nh" ::= V "pkt" + 14 ;;
    "nh$b" ::= V "pkt$b" ;;
    "nh$e" ::= V "pkt$e") ;;
   WHEN (BV.cast 64 (V "flen") <? 30) (
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "rl" ::= 16 ;;
   (CALL "alloca" [208] ;;
    "reply" ::= G "ret_alloca" + 0 ;;
    "reply$b" ::= G "ret_alloca$b" ;;
    "reply$e" ::= G "ret_alloca$e") ;;
   ("reh" ::= V "reply" + 2 ;;
    "reh$b" ::= V "reply$b" ;;
    "reh$e" ::= V "reply$e") ;;
   ("rnh" ::= V "reply" + 16 ;;
    "rnh$b" ::= V "reply$b" ;;
    "rnh$e" ::= V "reply$e") ;;
   CALL "memset" [V "reply" + 0, V "reply$b", V "reply$e", 0, 208] ;;
   CALL "memset" [V "reh" + 0, V "reh$b", V "reh$e", 255, 6] ;;
   ("k" ::= V "reh" + 6 ;;
    "k$b" ::= V "reh$b" ;;
    "k$e" ::= V "reh$e") ;;
   CALL "memset" [V "k" + 0, V "k$b", V "k$e", 255, 6] ;;
   ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 35064 255) 8) (BV.lshr 16 (BV.band 16 35064 65280) 8) ;;
    "$a" ::= V "reh" + 12 ;;
    ASSERT (V "reh$b" <=? V "reh" + 12 &&? V "reh" + 12 + 2 <=? V "reh$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("h" ::= 0 ;;
    "h$b" ::= 0 ;;
    "h$e" ::= 0) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 30) (
     ("$a" ::= G "mgmt_table" + 8 * V "i" ;;
      ASSERT (G "mgmt_table$b" <=? G "mgmt_table" + 8 * V "i" &&? G "mgmt_table" + 8 * V "i" + 1 <=? G "mgmt_table$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "nh" + 4 ;;
      ASSERT (V "nh$b" <=? V "nh" + 4 &&? V "nh" + 4 + 1 <=? V "nh$e") ;;
      "ty" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "t" ==? V "ty" + 128) (
       ("h" ::= G "mgmt_table" + 8 * V "i" ;;
        "h$b" ::= G "mgmt_table$b" ;;
        "h$e" ::= G "mgmt_table$e") ;;
       "i" ::= 30) (
       "i" ::= V "i" + 1)) ;;
   ("$a" ::= V "nh" + 0 ;;
    ASSERT (V "nh$b" <=? V "nh" + 0 &&? V "nh" + 0 + 1 <=? V "nh$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "rnh" + 0 ;;
    ASSERT (V "rnh$b" <=? V "rnh" + 0 &&? V "rnh" + 0 + 1 <=? V "rnh$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= V "rnh" + 1 ;;
    ASSERT (V "rnh$b" <=? V "rnh" + 1 &&? V "rnh" + 1 + 1 <=? V "rnh$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$a" ::= V "nh" + 3 ;;
    ASSERT (V "nh$b" <=? V "nh" + 3 &&? V "nh" + 3 + 1 <=? V "nh$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "rnh" + 3 ;;
    ASSERT (V "rnh$b" <=? V "rnh" + 3 &&? V "rnh" + 3 + 1 <=? V "rnh$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$a" ::= V "nh" + 4 ;;
    ASSERT (V "nh$b" <=? V "nh" + 4 &&? V "nh" + 4 + 1 <=? V "nh$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$v" ::= V "x" + 128 ;;
    "$a" ::= V "rnh" + 4 ;;
    ASSERT (V "rnh$b" <=? V "rnh" + 4 &&? V "rnh" + 4 + 1 <=? V "rnh$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$a" ::= V "nh" + 5 ;;
    ASSERT (V "nh$b" <=? V "nh" + 5 &&? V "nh" + 5 + 1 <=? V "nh$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "rnh" + 5 ;;
    ASSERT (V "rnh$b" <=? V "rnh" + 5 &&? V "rnh" + 5 + 1 <=? V "rnh$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   IF (V "h" !=? 0) (
     (("$a" ::= V "h" + 4 ;;
       ASSERT (V "h$b" <=? V "h" + 4 &&? V "h" + 4 + 4 <=? V "h$e") ;;
       "pl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "pl" >=? 2147483648) ("pl" ::= V "pl" - 4294967296)) ;;
     ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "pl") 255) 8) (BV.lshr 16 (BV.band 16 (V "pl") 65280) 8) ;;
      "$a" ::= V "rnh" + 6 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 6 &&? V "rnh" + 6 + 2 <=? V "rnh$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "rnh" + 16 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 16 &&? V "rnh" + 16 + 2 <=? V "rnh$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "rnh" + 18 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 18 &&? V "rnh" + 18 + 2 <=? V "rnh$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$a" ::= V "h" + 0 ;;
      ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "t" ==? 138) (
       CALL "mgmt_carrier" [V "s" + 0, V "s$b", V "s$e", V "nh" + 0, V "nh$b", V "nh$e", V "rnh" + 0, V "rnh$b", V "rnh$e"]) (
       IF (V "t" ==? 149) (
         CALL "mgmt_version" [V "s" + 0, V "s$b", V "s$e", V "nh" + 0, V "nh$b", V "nh$e", V "rnh" + 0, V "rnh$b", V "rnh$e"]) (
         IF (V "t" ==? 150) (
           CALL "mgmt_caps" [V "s" + 0, V "s$b", V "s$e", V "nh" + 0, V "nh$b", V "nh$e", V "rnh" + 0, V "rnh$b", V "rnh$e"]) (
           IF (V "t" ==? 151) (
             CALL "mgmt_params" [V "s" + 0, V "s$b", V "s$e", V "nh" + 0, V "nh$b", V "nh$e", V "rnh" + 0, V "rnh$b", V "rnh$e"]) (
             WHEN (V "t" ==? 208) (
               CALL "mgmt_oem" [V "s" + 0, V "s$b", V "s$e", V "nh" + 0, V "nh$b", V "nh$e", V "rnh" + 0, V "rnh$b", V "rnh$e"]))))) ;;
     ("$a" ::= V "rnh" + 6 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 6 &&? V "rnh" + 6 + 2 <=? V "rnh$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "rl" ::= V "rl" + BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (BV.band 16 (V "x") 65280) 8)) (
     ("$v" ::= 0 ;;
      "$a" ::= V "rnh" + 6 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 6 &&? V "rnh" + 6 + 2 <=? V "rnh$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 2 255) 8) (BV.lshr 16 (BV.band 16 2 65280) 8) ;;
      "$a" ::= V "rnh" + 16 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 16 &&? V "rnh" + 16 + 2 <=? V "rnh$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 32767 255) 8) (BV.lshr 16 (BV.band 16 32767 65280) 8) ;;
     "$a" ::= V "rnh" + 18 ;;
     ASSERT (V "rnh$b" <=? V "rnh" + 18 &&? V "rnh" + 18 + 2 <=? V "rnh$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
   CALL "mgmt_sum" [V "rnh" + 0, V "rnh$b", V "rnh$e", V "rl"] ;;
   ("pc" ::= V "rnh" + V "rl" ;;
    "pc$b" ::= V "rnh$b" ;;
    "pc$e" ::= V "rnh$e") ;;
   ("$v" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (G "ret_mgmt_sum") 255) 24) (BV.shl 32 (BV.band 32 (G "ret_mgmt_sum") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (G "ret_mgmt_sum") 16711680) 8) (BV.band 32 (BV.lshr 32 (G "ret_mgmt_sum") 24) 255)) ;;
    "$a" ::= V "pc" + 0 ;;
    ASSERT (V "pc$b" <=? V "pc" + 0 &&? V "pc" + 0 + 4 <=? V "pc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   "rl" ::= V "rl" + 4 ;;
   ("k" ::= V "reply" + 2 ;;
    "k$b" ::= V "reply$b" ;;
    "k$e" ::= V "reply$e") ;;
   CALL "frame_out" [V "s" + 0, V "s$b", V "s$e", V "k" + 0, V "k$b", V "k$e", 14 + V "rl"]) ;;
  G "stk_top" ::= V "$sp"

def mgmt_carrierBody : Cmd :=
  ("$v" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 1 255) 24) (BV.shl 32 (BV.band 32 1 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 1 16711680) 8) (BV.band 32 (BV.lshr 32 1 24) 255)) ;;
   "$a" ::= V "rnh" + 20 ;;
   ASSERT (V "rnh$b" <=? V "rnh" + 20 &&? V "rnh" + 20 + 4 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_mgmt_carrier" ::= 0 ;;
  RET

def mgmt_versionBody : Cmd :=
  ("$v" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 4059099136 255) 24) (BV.shl 32 (BV.band 32 4059099136 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 4059099136 16711680) 8) (BV.band 32 (BV.lshr 32 4059099136 24) 255)) ;;
   "$a" ::= V "rnh" + 20 ;;
   ASSERT (V "rnh$b" <=? V "rnh" + 20 &&? V "rnh" + 20 + 4 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "s" + 156 ;;
   ASSERT (V "s$b" <=? V "s" + 156 &&? V "s" + 156 + 4 <=? V "s$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 255) 24) (BV.shl 32 (BV.band 32 (V "x") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "x") 16711680) 8) (BV.band 32 (BV.lshr 32 (V "x") 24) 255)) ;;
   "$a" ::= V "rnh" + (20 + 32) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 32) &&? V "rnh" + (20 + 32) + 4 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_mgmt_version" ::= 0 ;;
  RET

def mgmt_capsBody : Cmd :=
  ("$v" ::= 4294967295 ;;
   "$a" ::= V "rnh" + 20 ;;
   ASSERT (V "rnh$b" <=? V "rnh" + 20 &&? V "rnh" + 20 + 4 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 4294967295 ;;
   "$a" ::= V "rnh" + (20 + 4) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 4) &&? V "rnh" + (20 + 4) + 4 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 4294967295 ;;
   "$a" ::= V "rnh" + (20 + 8) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 8) &&? V "rnh" + (20 + 8) + 4 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 4294967295 ;;
   "$a" ::= V "rnh" + (20 + 12) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 12) &&? V "rnh" + (20 + 12) + 4 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 4294967295 ;;
   "$a" ::= V "rnh" + (20 + 16) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 16) &&? V "rnh" + (20 + 16) + 4 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 255 ;;
   "$a" ::= V "rnh" + (20 + 26) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 26) &&? V "rnh" + (20 + 26) + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "rnh" + (20 + 23) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 23) &&? V "rnh" + (20 + 23) + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_mgmt_caps" ::= 0 ;;
  RET

def mgmt_paramsBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "rnh" + 20 ;;
   ASSERT (V "rnh$b" <=? V "rnh" + 20 &&? V "rnh" + 20 + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "rnh" + (20 + 3) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 3) &&? V "rnh" + (20 + 3) + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "rnh" + (20 + 4) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 4) &&? V "rnh" + (20 + 4) + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "rnh" + (20 + 6) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 6) &&? V "rnh" + (20 + 6) + 2 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  G "ret_mgmt_params" ::= 0 ;;
  RET

def mgmt_oemBody : Cmd :=
  ("$a" ::= V "nh" + 16 ;;
   ASSERT (V "nh$b" <=? V "nh" + 16 &&? V "nh" + 16 + 4 <=? V "nh$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "id" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 255) 24) (BV.shl 32 (BV.band 32 (V "x") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "x") 16711680) 8) (BV.band 32 (BV.lshr 32 (V "x") 24) 255)) ;;
  ("$a" ::= V "nh" + 16 ;;
   ASSERT (V "nh$b" <=? V "nh" + 16 &&? V "nh" + 16 + 4 <=? V "nh$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "rnh" + 20 ;;
   ASSERT (V "rnh$b" <=? V "rnh" + 20 &&? V "rnh" + 20 + 4 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "s" + 156 ;;
   ASSERT (V "s$b" <=? V "s" + 156 &&? V "s" + 156 + 4 <=? V "s$e") ;;
   "mine" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "id" !=? V "mine") (
    (("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 8 255) 8) (BV.lshr 16 (BV.band 16 8 65280) 8) ;;
      "$a" ::= V "rnh" + 6 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 6 &&? V "rnh" + 6 + 2 <=? V "rnh$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 3 255) 8) (BV.lshr 16 (BV.band 16 3 65280) 8) ;;
      "$a" ::= V "rnh" + 16 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 16 &&? V "rnh" + 16 + 2 <=? V "rnh$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 32767 255) 8) (BV.lshr 16 (BV.band 16 32767 65280) 8) ;;
     "$a" ::= V "rnh" + 18 ;;
     ASSERT (V "rnh$b" <=? V "rnh" + 18 &&? V "rnh" + 18 + 2 <=? V "rnh$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    G "ret_mgmt_oem" ::= -2 ;;
    RET) ;;
  IF (V "id" ==? 33049) (
    "has" ::= 1) (
    IF (V "id" ==? 4413) ("has" ::= 0) (IF (V "id" ==? 343) ("has" ::= 0) ("has" ::= 0))) ;;
  WHEN (V "has" ==? 0) (
    (("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 8 255) 8) (BV.lshr 16 (BV.band 16 8 65280) 8) ;;
      "$a" ::= V "rnh" + 6 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 6 &&? V "rnh" + 6 + 2 <=? V "rnh$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 3 255) 8) (BV.lshr 16 (BV.band 16 3 65280) 8) ;;
      "$a" ::= V "rnh" + 16 ;;
      ASSERT (V "rnh$b" <=? V "rnh" + 16 &&? V "rnh" + 16 + 2 <=? V "rnh$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 32767 255) 8) (BV.lshr 16 (BV.band 16 32767 65280) 8) ;;
     "$a" ::= V "rnh" + 18 ;;
     ASSERT (V "rnh$b" <=? V "rnh" + 18 &&? V "rnh" + 18 + 2 <=? V "rnh$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    G "ret_mgmt_oem" ::= -2 ;;
    RET) ;;
  CALL "mgmt_maker_cmd" [V "s" + 0, V "s$b", V "s$e", V "nh" + 0, V "nh$b", V "nh$e", V "rnh" + 0, V "rnh$b", V "rnh$e"] ;;
  G "ret_mgmt_oem" ::= G "ret_mgmt_maker_cmd" ;;
  RET

def mgmt_maker_cmdBody : Cmd :=
  ("$a" ::= V "nh" + 20 ;;
   ASSERT (V "nh$b" <=? V "nh" + 20 &&? V "nh" + 20 + 1 <=? V "nh$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "rnh" + (20 + 4) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 4) &&? V "rnh" + (20 + 4) + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "nh" + (20 + 1) ;;
   ASSERT (V "nh$b" <=? V "nh" + (20 + 1) &&? V "nh" + (20 + 1) + 1 <=? V "nh$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "rnh" + (20 + 5) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 5) &&? V "rnh" + (20 + 5) + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "nh" + (20 + 2) ;;
   ASSERT (V "nh$b" <=? V "nh" + (20 + 2) &&? V "nh" + (20 + 2) + 1 <=? V "nh$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "rnh" + (20 + 6) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 6) &&? V "rnh" + (20 + 6) + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "nh" + (20 + 3) ;;
   ASSERT (V "nh$b" <=? V "nh" + (20 + 3) &&? V "nh" + (20 + 3) + 1 <=? V "nh$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "x" ;;
   "$a" ::= V "rnh" + (20 + 7) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 7) &&? V "rnh" + (20 + 7) + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "nh" + (20 + 1) ;;
   ASSERT (V "nh$b" <=? V "nh" + (20 + 1) &&? V "nh" + (20 + 1) + 1 <=? V "nh$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "c" ==? 0) (
    ("$a" ::= V "nh" + (20 + 2) ;;
     ASSERT (V "nh$b" <=? V "nh" + (20 + 2) &&? V "nh" + (20 + 2) + 1 <=? V "nh$e") ;;
     "p" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "p" ==? 27) (
      CALL "mgmt_hw_query" [V "s" + 0, V "s$b", V "s$e", V "nh" + 0, V "nh$b", V "nh$e", V "rnh" + 0, V "rnh$b", V "rnh$e"] ;;
      G "ret_mgmt_maker_cmd" ::= G "ret_mgmt_hw_query" ;;
      RET)) ;;
  (("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 8 255) 8) (BV.lshr 16 (BV.band 16 8 65280) 8) ;;
    "$a" ::= V "rnh" + 6 ;;
    ASSERT (V "rnh$b" <=? V "rnh" + 6 &&? V "rnh" + 6 + 2 <=? V "rnh$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 3 255) 8) (BV.lshr 16 (BV.band 16 3 65280) 8) ;;
    "$a" ::= V "rnh" + 16 ;;
    ASSERT (V "rnh$b" <=? V "rnh" + 16 &&? V "rnh" + 16 + 2 <=? V "rnh$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   "$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 32767 255) 8) (BV.lshr 16 (BV.band 16 32767 65280) 8) ;;
   "$a" ::= V "rnh" + 18 ;;
   ASSERT (V "rnh$b" <=? V "rnh" + 18 &&? V "rnh" + 18 + 2 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  G "ret_mgmt_maker_cmd" ::= -2 ;;
  RET

def mgmt_hw_queryBody : Cmd :=
  ("$v" ::= BV.bor 16 (BV.shl 16 (BV.band 16 24 255) 8) (BV.lshr 16 (BV.band 16 24 65280) 8) ;;
   "$a" ::= V "rnh" + 6 ;;
   ASSERT (V "rnh$b" <=? V "rnh" + 6 &&? V "rnh" + 6 + 2 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  "set" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 6) (
    ("$a" ::= V "s" + (160 + V "i") ;;
     ASSERT (V "s$b" <=? V "s" + (160 + V "i") &&? V "s" + (160 + V "i") + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" !=? 0) (
      "set" ::= 1 ;;
      "i" ::= 6) (
      "i" ::= V "i" + 1)) ;;
  ("$v" ::= V "set" ;;
   "$a" ::= V "rnh" + (20 + 4) ;;
   ASSERT (V "rnh$b" <=? V "rnh" + (20 + 4) &&? V "rnh" + (20 + 4) + 1 <=? V "rnh$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("t" ::= V "rnh" + (20 + 12) ;;
   "t$b" ::= V "rnh$b" ;;
   "t$e" ::= V "rnh$e") ;;
  ("k" ::= V "s" + 160 ;;
   "k$b" ::= V "s$b" ;;
   "k$e" ::= V "s$e") ;;
  CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "k" + 0, V "k$b", V "k$e", 6] ;;
  G "ret_mgmt_hw_query" ::= 0 ;;
  RET

def mgmt_sumBody : Cmd :=
  "sum" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "len") (
    ("$a" ::= V "data" + V "i" ;;
     ASSERT (V "data$b" <=? V "data" + V "i" &&? V "data" + V "i" + 1 <=? V "data$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "data" + (V "i" + 1) ;;
     ASSERT (V "data$b" <=? V "data" + (V "i" + 1) &&? V "data" + (V "i" + 1) + 1 <=? V "data$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    "sum" ::= BV.add 32 (V "sum") (V "a" * 256 + V "b") ;;
    "i" ::= V "i" + 2) ;;
  G "ret_mgmt_sum" ::= BV.sub 32 0 (V "sum") ;;
  RET

def frame_outBody : Cmd :=
  WHEN (G "h_nrep" <? 4) (
    ("$v" ::= V "len" ;;
     "$a" ::= G "h_lg" + 16 * G "h_nrep" ;;
     ASSERT (G "h_lg$b" <=? G "h_lg" + 16 * G "h_nrep" &&? G "h_lg" + 16 * G "h_nrep" + 8 <=? G "h_lg$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    CALL "digest" [V "buf" + 0, V "buf$b", V "buf$e", V "len"] ;;
    "$v" ::= G "ret_digest" ;;
    "$a" ::= G "h_lg" + (16 * G "h_nrep" + 8) ;;
    ASSERT (G "h_lg$b" <=? G "h_lg" + (16 * G "h_nrep" + 8) &&? G "h_lg" + (16 * G "h_nrep" + 8) + 8 <=? G "h_lg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  G "h_nrep" ::= G "h_nrep" + 1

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

/-- The side-band management responder (`mgmt_input` of the library code).
The harness sets the context's manufacturer id to one of 0, 0x8119, 0x113d
and 0x157 (`in[0] % 4`) and, when bit 2 of `in[0]` is set, its side-band
hardware address, then passes up to 4 frames from the records of the rest of
the input (a length byte and the bytes), each in a heap block of exactly
its length. Its frame output logs the length and a digest of each answer
(the first 4); then the answer count is logged. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_mgmt_input" : GVar), ("ret_mgmt_carrier" : GVar), ("ret_mgmt_version" : GVar), ("ret_mgmt_caps" : GVar), ("ret_mgmt_params" : GVar), ("ret_mgmt_oem" : GVar), ("ret_mgmt_maker_cmd" : GVar), ("ret_mgmt_hw_query" : GVar), ("ret_mgmt_sum" : GVar), ("ret_frame_out" : GVar), ("ret_digest" : GVar), ("h_kind" : GVar), ("h_nrep" : GVar), ("h_lg" : GVar), ("h_lg$b" : GVar), ("h_lg$e" : GVar), ("mgmt_table" : GVar), ("mgmt_table$b" : GVar), ("mgmt_table$e" : GVar)]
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
    (("main", proc [] [("a" : Var), ("pos" : Var), ("len" : Var), ("k" : Var), ("x" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("f" : Var), ("f$b" : Var), ("f$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("$a" : Var), ("$v" : Var)] mainBody) : PName × Proc),
    (("mgmt_input", proc ["s", "s$b", "s$e", "pkt", "pkt$b", "pkt$e", "flen"] [("i" : Var), ("t" : Var), ("ty" : Var), ("x" : Var), ("pl" : Var), ("rl" : Var), ("nh" : Var), ("nh$b" : Var), ("nh$e" : Var), ("reply" : Var), ("reply$b" : Var), ("reply$e" : Var), ("reh" : Var), ("reh$b" : Var), ("reh$e" : Var), ("rnh" : Var), ("rnh$b" : Var), ("rnh$e" : Var), ("h" : Var), ("h$b" : Var), ("h$e" : Var), ("pc" : Var), ("pc$b" : Var), ("pc$e" : Var), ("k" : Var), ("k$b" : Var), ("k$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] mgmt_inputBody) : PName × Proc),
    (("mgmt_carrier", proc ["s", "s$b", "s$e", "nh", "nh$b", "nh$e", "rnh", "rnh$b", "rnh$e"] ["$a", "$v"] mgmt_carrierBody) : PName × Proc),
    (("mgmt_version", proc ["s", "s$b", "s$e", "nh", "nh$b", "nh$e", "rnh", "rnh$b", "rnh$e"] ["x", "$a", "$v"] mgmt_versionBody) : PName × Proc),
    (("mgmt_caps", proc ["s", "s$b", "s$e", "nh", "nh$b", "nh$e", "rnh", "rnh$b", "rnh$e"] ["$a", "$v"] mgmt_capsBody) : PName × Proc),
    (("mgmt_params", proc ["s", "s$b", "s$e", "nh", "nh$b", "nh$e", "rnh", "rnh$b", "rnh$e"] ["$a", "$v"] mgmt_paramsBody) : PName × Proc),
    (("mgmt_oem", proc ["s", "s$b", "s$e", "nh", "nh$b", "nh$e", "rnh", "rnh$b", "rnh$e"] ["x", "id", "mine", "has", "$a", "$v"] mgmt_oemBody) : PName × Proc),
    (("mgmt_maker_cmd", proc ["s", "s$b", "s$e", "nh", "nh$b", "nh$e", "rnh", "rnh$b", "rnh$e"] ["x", "c", "p", "$a", "$v"] mgmt_maker_cmdBody) : PName × Proc),
    (("mgmt_hw_query", proc ["s", "s$b", "s$e", "nh", "nh$b", "nh$e", "rnh", "rnh$b", "rnh$e"] ["set", "i", "x", "k", "k$b", "k$e", "t", "t$b", "t$e", "$a", "$v"] mgmt_hw_queryBody) : PName × Proc),
    (("mgmt_sum", proc ["data", "data$b", "data$e", "len"] ["sum", "i", "a", "b", "$a", "$v"] mgmt_sumBody) : PName × Proc),
    (("frame_out", proc ["s", "s$b", "s$e", "buf", "buf$b", "buf$e", "len"] ["$a", "$v"] frame_outBody) : PName × Proc),
    (("digest", proc ["p", "p$b", "p$e", "k"] ["h", "i", "x", "$a", "$v"] digestBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T8663
