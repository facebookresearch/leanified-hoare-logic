/-
  memsafe benchmark `memsafe_641`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T641Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T641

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
   G "g_resize" ::= 1 ;;
   (CALL "galloc" [2] ;;
    (G "s_quote" ::= G "ret_galloc" + 0 ;;
     G "s_quote$b" ::= G "ret_galloc$b" ;;
     G "s_quote$e" ::= G "ret_galloc$e") ;;
    (("$v" ::= 34 ;;
      "$a" ::= G "s_quote" + 0 ;;
      ASSERT (G "s_quote$b" <=? G "s_quote" + 0 &&? G "s_quote" + 0 + 1 <=? G "s_quote$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "s_quote" + 1 ;;
      ASSERT (G "s_quote$b" <=? G "s_quote" + 1 &&? G "s_quote" + 1 + 1 <=? G "s_quote$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "galloc" [3] ;;
    (G "s_bslash" ::= G "ret_galloc" + 0 ;;
     G "s_bslash$b" ::= G "ret_galloc$b" ;;
     G "s_bslash$e" ::= G "ret_galloc$e") ;;
    (("$v" ::= 92 ;;
      "$a" ::= G "s_bslash" + 0 ;;
      ASSERT (G "s_bslash$b" <=? G "s_bslash" + 0 &&? G "s_bslash" + 0 + 1 <=? G "s_bslash$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 92 ;;
      "$a" ::= G "s_bslash" + 1 ;;
      ASSERT (G "s_bslash$b" <=? G "s_bslash" + 1 &&? G "s_bslash" + 1 + 1 <=? G "s_bslash$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "s_bslash" + 2 ;;
      ASSERT (G "s_bslash$b" <=? G "s_bslash" + 2 &&? G "s_bslash" + 2 + 1 <=? G "s_bslash$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "galloc" [3] ;;
    (G "s_dquote" ::= G "ret_galloc" + 0 ;;
     G "s_dquote$b" ::= G "ret_galloc$b" ;;
     G "s_dquote$e" ::= G "ret_galloc$e") ;;
    (("$v" ::= 92 ;;
      "$a" ::= G "s_dquote" + 0 ;;
      ASSERT (G "s_dquote$b" <=? G "s_dquote" + 0 &&? G "s_dquote" + 0 + 1 <=? G "s_dquote$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 34 ;;
      "$a" ::= G "s_dquote" + 1 ;;
      ASSERT (G "s_dquote$b" <=? G "s_dquote" + 1 &&? G "s_dquote" + 1 + 1 <=? G "s_dquote$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "s_dquote" + 2 ;;
      ASSERT (G "s_dquote$b" <=? G "s_dquote" + 2 &&? G "s_dquote" + 2 + 1 <=? G "s_dquote$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "galloc" [3] ;;
    (G "s_bs" ::= G "ret_galloc" + 0 ;;
     G "s_bs$b" ::= G "ret_galloc$b" ;;
     G "s_bs$e" ::= G "ret_galloc$e") ;;
    (("$v" ::= 92 ;;
      "$a" ::= G "s_bs" + 0 ;;
      ASSERT (G "s_bs$b" <=? G "s_bs" + 0 &&? G "s_bs" + 0 + 1 <=? G "s_bs$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 98 ;;
      "$a" ::= G "s_bs" + 1 ;;
      ASSERT (G "s_bs$b" <=? G "s_bs" + 1 &&? G "s_bs" + 1 + 1 <=? G "s_bs$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "s_bs" + 2 ;;
      ASSERT (G "s_bs$b" <=? G "s_bs" + 2 &&? G "s_bs" + 2 + 1 <=? G "s_bs$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "galloc" [3] ;;
    (G "s_ff" ::= G "ret_galloc" + 0 ;;
     G "s_ff$b" ::= G "ret_galloc$b" ;;
     G "s_ff$e" ::= G "ret_galloc$e") ;;
    (("$v" ::= 92 ;;
      "$a" ::= G "s_ff" + 0 ;;
      ASSERT (G "s_ff$b" <=? G "s_ff" + 0 &&? G "s_ff" + 0 + 1 <=? G "s_ff$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 102 ;;
      "$a" ::= G "s_ff" + 1 ;;
      ASSERT (G "s_ff$b" <=? G "s_ff" + 1 &&? G "s_ff" + 1 + 1 <=? G "s_ff$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "s_ff" + 2 ;;
      ASSERT (G "s_ff$b" <=? G "s_ff" + 2 &&? G "s_ff" + 2 + 1 <=? G "s_ff$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "galloc" [3] ;;
    (G "s_nl" ::= G "ret_galloc" + 0 ;;
     G "s_nl$b" ::= G "ret_galloc$b" ;;
     G "s_nl$e" ::= G "ret_galloc$e") ;;
    (("$v" ::= 92 ;;
      "$a" ::= G "s_nl" + 0 ;;
      ASSERT (G "s_nl$b" <=? G "s_nl" + 0 &&? G "s_nl" + 0 + 1 <=? G "s_nl$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 110 ;;
      "$a" ::= G "s_nl" + 1 ;;
      ASSERT (G "s_nl$b" <=? G "s_nl" + 1 &&? G "s_nl" + 1 + 1 <=? G "s_nl$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "s_nl" + 2 ;;
      ASSERT (G "s_nl$b" <=? G "s_nl" + 2 &&? G "s_nl" + 2 + 1 <=? G "s_nl$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "galloc" [3] ;;
    (G "s_cr" ::= G "ret_galloc" + 0 ;;
     G "s_cr$b" ::= G "ret_galloc$b" ;;
     G "s_cr$e" ::= G "ret_galloc$e") ;;
    (("$v" ::= 92 ;;
      "$a" ::= G "s_cr" + 0 ;;
      ASSERT (G "s_cr$b" <=? G "s_cr" + 0 &&? G "s_cr" + 0 + 1 <=? G "s_cr$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 114 ;;
      "$a" ::= G "s_cr" + 1 ;;
      ASSERT (G "s_cr$b" <=? G "s_cr" + 1 &&? G "s_cr" + 1 + 1 <=? G "s_cr$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "s_cr" + 2 ;;
      ASSERT (G "s_cr$b" <=? G "s_cr" + 2 &&? G "s_cr" + 2 + 1 <=? G "s_cr$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "galloc" [3] ;;
    (G "s_tab" ::= G "ret_galloc" + 0 ;;
     G "s_tab$b" ::= G "ret_galloc$b" ;;
     G "s_tab$e" ::= G "ret_galloc$e") ;;
    (("$v" ::= 92 ;;
      "$a" ::= G "s_tab" + 0 ;;
      ASSERT (G "s_tab$b" <=? G "s_tab" + 0 &&? G "s_tab" + 0 + 1 <=? G "s_tab$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 116 ;;
      "$a" ::= G "s_tab" + 1 ;;
      ASSERT (G "s_tab$b" <=? G "s_tab" + 1 &&? G "s_tab" + 1 + 1 <=? G "s_tab$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "s_tab" + 2 ;;
      ASSERT (G "s_tab$b" <=? G "s_tab" + 2 &&? G "s_tab" + 2 + 1 <=? G "s_tab$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    CALL "galloc" [3] ;;
    (G "s_slash" ::= G "ret_galloc" + 0 ;;
     G "s_slash$b" ::= G "ret_galloc$b" ;;
     G "s_slash$e" ::= G "ret_galloc$e") ;;
    (("$v" ::= 92 ;;
      "$a" ::= G "s_slash" + 0 ;;
      ASSERT (G "s_slash$b" <=? G "s_slash" + 0 &&? G "s_slash" + 0 + 1 <=? G "s_slash$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 47 ;;
      "$a" ::= G "s_slash" + 1 ;;
      ASSERT (G "s_slash$b" <=? G "s_slash" + 1 &&? G "s_slash" + 1 + 1 <=? G "s_slash$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= G "s_slash" + 2 ;;
      ASSERT (G "s_slash$b" <=? G "s_slash" + 2 &&? G "s_slash" + 2 + 1 <=? G "s_slash$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
    SKIP) ;;
   IF (G "$n" <? 1) (
     G "h_short" ::= 1) (
     "opts" ::= 0 ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (BV.band 32 (V "b") 1 !=? 0) ("opts" ::= 1024) ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (BV.band 32 (V "b") 2 !=? 0) ("opts" ::= BV.bor 64 (V "opts") 64) ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     "size" ::= BV.mul 64 (BV.lshr 32 (V "b") 2) 2 ;;
     CALL "calloc" [V "size", 1] ;;
     (G "h_data" ::= G "ret_calloc" + 0 ;;
      G "h_data$b" ::= G "ret_calloc$b" ;;
      G "h_data$e" ::= G "ret_calloc$e") ;;
     CALL "alloca" [24] ;;
     (G "h_ctx" ::= G "ret_alloca" + 0 ;;
      G "h_ctx$b" ::= G "ret_alloca$b" ;;
      G "h_ctx$e" ::= G "ret_alloca$e") ;;
     ("$v" ::= V "size" ;;
      "$a" ::= G "h_ctx" + 0 ;;
      ASSERT (G "h_ctx$b" <=? G "h_ctx" + 0 &&? G "h_ctx" + 0 + 8 <=? G "h_ctx$e") ;;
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
      "$a" ::= G "h_ctx" + 8 ;;
      ASSERT (G "h_ctx$b" <=? G "h_ctx" + 8 &&? G "h_ctx" + 8 + 8 <=? G "h_ctx$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     ("$v" ::= G "h_data" ;;
      "$a" ::= G "h_ctx" + 16 ;;
      ASSERT (G "h_ctx$b" <=? G "h_ctx" + 16 &&? G "h_ctx" + 16 + 8 <=? G "h_ctx$e") ;;
      "mbase"⟦V "$a"⟧ ::= G "h_data$b" ;;
      "mend"⟦V "$a"⟧ ::= G "h_data$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     CALL "emit_quoted" [G "$in" + 1, G "$in$b", G "$in$e", BV.sub 64 (G "$n") 1, 1, G "h_ctx" + 0, G "h_ctx$b", G "h_ctx$e", V "opts"] ;;
     G "h_r" ::= G "ret_emit_quoted")) ;;
  G "stk_top" ::= V "$sp"

def lead_lenBody : Cmd :=
  "u" ::= BV.cast 8 (V "b") ;;
  WHEN (V "u" <? 128) (
    G "ret_lead_len" ::= 1 ;;
    RET) ;;
  IF (V "u" >=? 128 &&? V "u" <=? 191) (
    G "ret_lead_len" ::= 0 ;;
    RET) (
    IF (V "u" ==? 192 ||? V "u" ==? 193) (
      G "ret_lead_len" ::= 0 ;;
      RET) (
      IF (V "u" >=? 194 &&? V "u" <=? 223) (
        G "ret_lead_len" ::= 2 ;;
        RET) (
        IF (V "u" >=? 224 &&? V "u" <=? 239) (
          G "ret_lead_len" ::= 3 ;;
          RET) (
          IF (V "u" >=? 240 &&? V "u" <=? 244) (
            G "ret_lead_len" ::= 4 ;;
            RET) (
            G "ret_lead_len" ::= 0 ;;
            RET)))))

def check_seqBody : Cmd :=
  "value" ::= 0 ;;
  ("$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
   "u" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "size" ==? 2) (
    "value" ::= BV.band 32 (V "u") 31) (
    IF (V "size" ==? 3) (
      "value" ::= BV.band 32 (V "u") 15) (
      IF (V "size" ==? 4) (
        "value" ::= BV.band 32 (V "u") 7) (
        G "ret_check_seq" ::= 0 ;;
        RET))) ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? V "size") (
    ("$a" ::= V "buf" + V "i" ;;
     ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
     "u" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "u" <? 128 ||? V "u" >? 191) (
      G "ret_check_seq" ::= 0 ;;
      RET) ;;
    "value" ::= V "value" * 64 + BV.band 32 (V "u") 63 ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  IF (V "value" >? 1114111) (
    G "ret_check_seq" ::= 0 ;;
    RET) (
    IF (V "value" >=? 55296 &&? V "value" <=? 57343) (
      G "ret_check_seq" ::= 0 ;;
      RET) (
      WHEN (V "size" ==? 2 &&? V "value" <? 128 ||? V "size" ==? 3 &&? V "value" <? 2048 ||? V "size" ==? 4 &&? V "value" <? 65536) (
        G "ret_check_seq" ::= 0 ;;
        RET))) ;;
  WHEN (V "cp" !=? 0) (
    "$v" ::= V "value" ;;
    "$a" ::= V "cp" + 0 ;;
    ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  G "ret_check_seq" ::= 1 ;;
  RET

def next_codeBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("vp" ::= G "ret_alloca" + 0 ;;
    "vp$b" ::= G "ret_alloca$b" ;;
    "vp$e" ::= G "ret_alloca$e") ;;
   WHEN (V "avail" ==? 0) (
     (G "ret_next_code" ::= V "buf" + 0 ;;
      G "ret_next_code$b" ::= V "buf$b" ;;
      G "ret_next_code$e" ::= V "buf$e") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("$a" ::= V "buf" + 0 ;;
     ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
   CALL "lead_len" [V "c"] ;;
   "count" ::= G "ret_lead_len" ;;
   WHEN (V "count" ==? 0) (
     (G "ret_next_code" ::= 0 ;;
      G "ret_next_code$b" ::= 0 ;;
      G "ret_next_code$e" ::= 0) ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   IF (V "count" ==? 1) (
     ("$a" ::= V "buf" + 0 ;;
      ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= V "c" ;;
     "$a" ::= V "vp" + 0 ;;
     ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 4 <=? V "vp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) (
     WHEN (V "avail" <? V "count") (
       (G "ret_next_code" ::= 0 ;;
        G "ret_next_code$b" ::= 0 ;;
        G "ret_next_code$e" ::= 0) ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     CALL "check_seq" [V "buf" + 0, V "buf$b", V "buf$e", V "count", V "vp" + 0, V "vp$b", V "vp$e"] ;;
     WHEN (G "ret_check_seq" ==? 0) (
       (G "ret_next_code" ::= 0 ;;
        G "ret_next_code$b" ::= 0 ;;
        G "ret_next_code$e" ::= 0) ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   WHEN (V "cp" !=? 0) (
     (("$a" ::= V "vp" + 0 ;;
       ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 4 <=? V "vp$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "c" >=? 2147483648) ("c" ::= V "c" - 4294967296)) ;;
     "$v" ::= V "c" ;;
     "$a" ::= V "cp" + 0 ;;
     ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   (G "ret_next_code" ::= V "buf" + V "count" ;;
    G "ret_next_code$b" ::= V "buf$b" ;;
    G "ret_next_code$e" ::= V "buf$e") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def mem_getBody : Cmd :=
  WHEN (V "k" ==? 0) (
    (G "ret_mem_get" ::= 0 ;;
     G "ret_mem_get$b" ::= 0 ;;
     G "ret_mem_get$e" ::= 0) ;;
    RET) ;;
  CALL "malloc" [V "k"] ;;
  (G "ret_mem_get" ::= G "ret_malloc" + 0 ;;
   G "ret_mem_get$b" ::= G "ret_malloc$b" ;;
   G "ret_mem_get$e" ::= G "ret_malloc$e") ;;
  RET

def mem_resizeBody : Cmd :=
  WHEN (G "g_resize" !=? 0) (
    CALL "realloc" [V "p" + 0, V "p$b", V "p$e", V "k"] ;;
    (G "ret_mem_resize" ::= G "ret_realloc" + 0 ;;
     G "ret_mem_resize$b" ::= G "ret_realloc$b" ;;
     G "ret_mem_resize$e" ::= G "ret_realloc$e") ;;
    RET) ;;
  IF (V "k" ==? 0) (
    WHEN (V "p" !=? 0) (CALL "free" [V "p" + 0, V "p$b", V "p$e"]) ;;
    (G "ret_mem_resize" ::= 0 ;;
     G "ret_mem_resize$b" ::= 0 ;;
     G "ret_mem_resize$e" ::= 0) ;;
    RET) (
    CALL "malloc" [V "k"] ;;
    ("q" ::= G "ret_malloc" + 0 ;;
     "q$b" ::= G "ret_malloc$b" ;;
     "q$e" ::= G "ret_malloc$e") ;;
    WHEN (V "q" !=? 0 &&? V "p" !=? 0) (
      IF (V "cur_k" <? V "k") ("m" ::= V "cur_k") ("m" ::= V "k") ;;
      CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "p" + 0, V "p$b", V "p$e", V "m"] ;;
      CALL "free" [V "p" + 0, V "p$b", V "p$e"]) ;;
    (G "ret_mem_resize" ::= V "q" + 0 ;;
     G "ret_mem_resize$b" ::= V "q$b" ;;
     G "ret_mem_resize$e" ::= V "q$e") ;;
    RET)

def acc_initBody : Cmd :=
  ("$v" ::= 16 ;;
   "$a" ::= V "a" + 16 ;;
   ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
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
   "$a" ::= V "a" + 8 ;;
   ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "a" + 16 ;;
   ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "mem_get" [V "k"] ;;
  ("$v" ::= G "ret_mem_get" ;;
   "$a" ::= V "a" + 0 ;;
   ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 8 <=? V "a$e") ;;
   "mbase"⟦V "$a"⟧ ::= G "ret_mem_get$b" ;;
   "mend"⟦V "$a"⟧ ::= G "ret_mem_get$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "a" + 0 ;;
   ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 8 <=? V "a$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "d" ==? 0) (
    G "ret_acc_init" ::= -1 ;;
    RET) ;;
  ("$a" ::= V "a" + 0 ;;
   ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 8 <=? V "a$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "d" + 0 ;;
   ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_acc_init" ::= 0 ;;
  RET

def acc_putBody : Cmd :=
  ("$a" ::= V "a" + 16 ;;
   ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
   "cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "a" + 8 ;;
   ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
   "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (BV.sub 64 (V "cap") (V "used") <=? V "k") (
    ("$a" ::= V "a" + 16 ;;
     ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
     "cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (BV.udiv 64 18446744073709551615 2 <? V "cap") (
      G "ret_acc_put" ::= -1 ;;
      RET) ;;
    WHEN (BV.sub 64 18446744073709551615 1 <? V "k") (
      G "ret_acc_put" ::= -1 ;;
      RET) ;;
    ("$a" ::= V "a" + 8 ;;
     ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
     "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (BV.sub 64 (BV.sub 64 18446744073709551615 1) (V "k") <? V "used") (
      G "ret_acc_put" ::= -1 ;;
      RET) ;;
    ("$a" ::= V "a" + 16 ;;
     ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
     "cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "x" ::= BV.mul 64 (V "cap") 2 ;;
    ("$a" ::= V "a" + 8 ;;
     ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
     "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "y" ::= BV.add 64 (BV.add 64 (V "used") (V "k")) 1 ;;
    IF (V "y" <? V "x") (
      ("$a" ::= V "a" + 16 ;;
       ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
       "cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "nk" ::= BV.mul 64 (V "cap") 2) (
      ("$a" ::= V "a" + 8 ;;
       ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
       "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "nk" ::= BV.add 64 (BV.add 64 (V "used") (V "k")) 1) ;;
    ("$a" ::= V "a" + 0 ;;
     ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 8 <=? V "a$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "a" + 16 ;;
     ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
     "cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "mem_resize" [V "d" + 0, V "d$b", V "d$e", V "cap", V "nk"] ;;
    ("nd" ::= G "ret_mem_resize" + 0 ;;
     "nd$b" ::= G "ret_mem_resize$b" ;;
     "nd$e" ::= G "ret_mem_resize$e") ;;
    WHEN (V "nd" ==? 0) (
      G "ret_acc_put" ::= -1 ;;
      RET) ;;
    ("$v" ::= V "nd" ;;
     "$a" ::= V "a" + 0 ;;
     ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 8 <=? V "a$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "nd$b" ;;
     "mend"⟦V "$a"⟧ ::= V "nd$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= V "nk" ;;
    "$a" ::= V "a" + 16 ;;
    ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  ("$a" ::= V "a" + 0 ;;
   ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 8 <=? V "a$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "a" + 8 ;;
   ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
   "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "memcpy" [V "d" + V "used", V "d$b", V "d$e", V "src" + 0, V "src$b", V "src$e", V "k"] ;;
  ("$a" ::= V "a" + 8 ;;
   ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
   "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "used") (V "k") ;;
   "$a" ::= V "a" + 8 ;;
   ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "a" + 0 ;;
   ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 8 <=? V "a$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "a" + 8 ;;
   ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
   "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "d" + V "used" ;;
   ASSERT (V "d$b" <=? V "d" + V "used" &&? V "d" + V "used" + 1 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_acc_put" ::= 0 ;;
  RET

def sink_cappedBody : Cmd :=
  ("$a" ::= V "ctx" + 8 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
   "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 8 <=? V "ctx$e") ;;
   "cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (BV.add 64 (V "used") (V "k") <=? V "cap") (
    ("$a" ::= V "ctx" + 16 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "ctx" + 8 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
     "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "memcpy" [V "d" + V "used", V "d$b", V "d$e", V "src" + 0, V "src$b", V "src$e", V "k"]) ;;
  ("$a" ::= V "ctx" + 8 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
   "used" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "used") (V "k") ;;
   "$a" ::= V "ctx" + 8 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_sink_capped" ::= 0 ;;
  RET

def sink_accBody : Cmd :=
  CALL "acc_put" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "src" + 0, V "src$b", V "src$e", V "k"] ;;
  G "ret_sink_acc" ::= G "ret_acc_put" ;;
  RET

def fmt_hexBody : Cmd :=
  "k" ::= 0 ;;
  ((WHEN (V "k" + 1 <? V "size") (
      "$v" ::= 92 ;;
      "$a" ::= V "s" + V "k" ;;
      ASSERT (V "s$b" <=? V "s" + V "k" &&? V "s" + V "k" + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "k" ::= V "k" + 1) ;;
   (WHEN (V "k" + 1 <? V "size") (
      "$v" ::= 117 ;;
      "$a" ::= V "s" + V "k" ;;
      ASSERT (V "s$b" <=? V "s" + V "k" &&? V "s" + V "k" + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "k" ::= V "k" + 1) ;;
   "nd" ::= 4 ;;
   WHILE (V "nd" <? 8 &&? BV.lshr 32 (V "a") (4 * V "nd") !=? 0) ("nd" ::= V "nd" + 1) ;;
   WHILE (V "nd" >? 0) (
     "nd" ::= V "nd" - 1 ;;
     "dg" ::= BV.band 32 (BV.lshr 32 (V "a") (4 * V "nd")) 15 ;;
     IF (V "dg" <? 10) (
       WHEN (V "k" + 1 <? V "size") (
         "$v" ::= 48 + V "dg" ;;
         "$a" ::= V "s" + V "k" ;;
         ASSERT (V "s$b" <=? V "s" + V "k" &&? V "s" + V "k" + 1 <=? V "s$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       "k" ::= V "k" + 1) (
       WHEN (V "k" + 1 <? V "size") (
         "$v" ::= 55 + V "dg" ;;
         "$a" ::= V "s" + V "k" ;;
         ASSERT (V "s$b" <=? V "s" + V "k" &&? V "s" + V "k" + 1 <=? V "s$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       "k" ::= V "k" + 1))) ;;
  WHEN (V "cnt" ==? 2) (
    (WHEN (V "k" + 1 <? V "size") (
       "$v" ::= 92 ;;
       "$a" ::= V "s" + V "k" ;;
       ASSERT (V "s$b" <=? V "s" + V "k" &&? V "s" + V "k" + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
     "k" ::= V "k" + 1) ;;
    (WHEN (V "k" + 1 <? V "size") (
       "$v" ::= 117 ;;
       "$a" ::= V "s" + V "k" ;;
       ASSERT (V "s$b" <=? V "s" + V "k" &&? V "s" + V "k" + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
     "k" ::= V "k" + 1) ;;
    "nd" ::= 4 ;;
    WHILE (V "nd" <? 8 &&? BV.lshr 32 (V "b") (4 * V "nd") !=? 0) ("nd" ::= V "nd" + 1) ;;
    WHILE (V "nd" >? 0) (
      "nd" ::= V "nd" - 1 ;;
      "dg" ::= BV.band 32 (BV.lshr 32 (V "b") (4 * V "nd")) 15 ;;
      IF (V "dg" <? 10) (
        WHEN (V "k" + 1 <? V "size") (
          "$v" ::= 48 + V "dg" ;;
          "$a" ::= V "s" + V "k" ;;
          ASSERT (V "s$b" <=? V "s" + V "k" &&? V "s" + V "k" + 1 <=? V "s$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
        "k" ::= V "k" + 1) (
        WHEN (V "k" + 1 <? V "size") (
          "$v" ::= 55 + V "dg" ;;
          "$a" ::= V "s" + V "k" ;;
          ASSERT (V "s$b" <=? V "s" + V "k" &&? V "s" + V "k" + 1 <=? V "s$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
        "k" ::= V "k" + 1))) ;;
  WHEN (V "size" >? 0) (
    IF (V "k" <? V "size") (
      "$v" ::= 0 ;;
      "$a" ::= V "s" + V "k" ;;
      ASSERT (V "s$b" <=? V "s" + V "k" &&? V "s" + V "k" + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      "$v" ::= 0 ;;
      "$a" ::= V "s" + (V "size" - 1) ;;
      ASSERT (V "s$b" <=? V "s" + (V "size" - 1) &&? V "s" + (V "size" - 1) + 1 <=? V "s$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP)) ;;
  G "ret_fmt_hex" ::= V "k" ;;
  RET

def emit_quotedBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("cp_cell" ::= G "ret_alloca" + 0 ;;
    "cp_cell$b" ::= G "ret_alloca$b" ;;
    "cp_cell$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "cp_cell" + 0 ;;
    ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "alloca" [13] ;;
   ("seq" ::= G "ret_alloca" + 0 ;;
    "seq$b" ::= G "ret_alloca$b" ;;
    "seq$e" ::= G "ret_alloca$e") ;;
   IF (V "tag" ==? 1) (
     CALL "sink_capped" [G "s_quote" + 0, G "s_quote$b", G "s_quote$e", 1, V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
     "r" ::= G "ret_sink_capped") (
     CALL "sink_acc" [G "s_quote" + 0, G "s_quote$b", G "s_quote$e", 1, V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
     "r" ::= G "ret_sink_acc") ;;
   WHEN (V "r" !=? 0) (
     G "ret_emit_quoted" ::= -1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("pos" ::= V "head" + 0 ;;
    "pos$b" ::= V "head$b" ;;
    "pos$e" ::= V "head$e") ;;
   ("fin" ::= V "head" + 0 ;;
    "fin$b" ::= V "head$b" ;;
    "fin$e" ::= V "head$e") ;;
   ("stop" ::= V "head" + V "len" ;;
    "stop$b" ::= V "head$b" ;;
    "stop$e" ::= V "head$e") ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     "scan" ::= 1 ;;
     WHILE (V "scan" ==? 1 &&? V "fin" <? V "stop") (
       CALL "next_code" [V "pos" + 0, V "pos$b", V "pos$e", V "stop" - V "pos", V "cp_cell" + 0, V "cp_cell$b", V "cp_cell$e"] ;;
       ("fin" ::= G "ret_next_code" + 0 ;;
        "fin$b" ::= G "ret_next_code$b" ;;
        "fin$e" ::= G "ret_next_code$e") ;;
       WHEN (V "fin" ==? 0) (
         G "ret_emit_quoted" ::= -1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       (("$a" ::= V "cp_cell" + 0 ;;
         ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
         "cp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "cp" >=? 2147483648) ("cp" ::= V "cp" - 4294967296)) ;;
       IF (V "cp" ==? 92 ||? V "cp" ==? 34 ||? V "cp" <? 32) (
         "scan" ::= 0) (
         (("$a" ::= V "cp_cell" + 0 ;;
           ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
           "cp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHEN (V "cp" >=? 2147483648) ("cp" ::= V "cp" - 4294967296)) ;;
         IF (BV.band 64 (V "opts") 1024 !=? 0 &&? V "cp" ==? 47) (
           "scan" ::= 0) (
           (("$a" ::= V "cp_cell" + 0 ;;
             ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
             "cp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            WHEN (V "cp" >=? 2147483648) ("cp" ::= V "cp" - 4294967296)) ;;
           IF (BV.band 64 (V "opts") 64 !=? 0 &&? V "cp" >? 127) (
             "scan" ::= 0) (
             "pos" ::= V "fin" + 0 ;;
             "pos$b" ::= V "fin$b" ;;
             "pos$e" ::= V "fin$e")))) ;;
     WHEN (V "pos" !=? V "head") (
       IF (V "tag" ==? 1) (
         CALL "sink_capped" [V "head" + 0, V "head$b", V "head$e", V "pos" - V "head", V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
         "r" ::= G "ret_sink_capped") (
         CALL "sink_acc" [V "head" + 0, V "head$b", V "head$e", V "pos" - V "head", V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
         "r" ::= G "ret_sink_acc") ;;
       WHEN (V "r" !=? 0) (
         G "ret_emit_quoted" ::= -1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     IF (V "fin" ==? V "pos") (
       "go" ::= 0) (
       ("elen" ::= 2 ;;
        (("$a" ::= V "cp_cell" + 0 ;;
          ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
          "cp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "cp" >=? 2147483648) ("cp" ::= V "cp" - 4294967296)) ;;
        IF (V "cp" ==? 92) (
          "esc" ::= G "s_bslash" + 0 ;;
          "esc$b" ::= G "s_bslash$b" ;;
          "esc$e" ::= G "s_bslash$e") (
          IF (V "cp" ==? 34) (
            "esc" ::= G "s_dquote" + 0 ;;
            "esc$b" ::= G "s_dquote$b" ;;
            "esc$e" ::= G "s_dquote$e") (
            IF (V "cp" ==? 8) (
              "esc" ::= G "s_bs" + 0 ;;
              "esc$b" ::= G "s_bs$b" ;;
              "esc$e" ::= G "s_bs$e") (
              IF (V "cp" ==? 12) (
                "esc" ::= G "s_ff" + 0 ;;
                "esc$b" ::= G "s_ff$b" ;;
                "esc$e" ::= G "s_ff$e") (
                IF (V "cp" ==? 10) (
                  "esc" ::= G "s_nl" + 0 ;;
                  "esc$b" ::= G "s_nl$b" ;;
                  "esc$e" ::= G "s_nl$e") (
                  IF (V "cp" ==? 13) (
                    "esc" ::= G "s_cr" + 0 ;;
                    "esc$b" ::= G "s_cr$b" ;;
                    "esc$e" ::= G "s_cr$e") (
                    IF (V "cp" ==? 9) (
                      "esc" ::= G "s_tab" + 0 ;;
                      "esc$b" ::= G "s_tab$b" ;;
                      "esc$e" ::= G "s_tab$e") (
                      IF (V "cp" ==? 47) (
                        "esc" ::= G "s_slash" + 0 ;;
                        "esc$b" ::= G "s_slash$b" ;;
                        "esc$e" ::= G "s_slash$e") (
                        (("$a" ::= V "cp_cell" + 0 ;;
                          ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
                          "cp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                         WHEN (V "cp" >=? 2147483648) ("cp" ::= V "cp" - 4294967296)) ;;
                        IF (V "cp" <? 65536) (
                          (("$a" ::= V "cp_cell" + 0 ;;
                            ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
                            "cp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                           WHEN (V "cp" >=? 2147483648) ("cp" ::= V "cp" - 4294967296)) ;;
                          CALL "fmt_hex" [V "seq" + 0, V "seq$b", V "seq$e", 13, 1, BV.cast 32 (V "cp"), 0] ;;
                          "elen" ::= 6) (
                          (("$a" ::= V "cp_cell" + 0 ;;
                            ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
                            "cp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                           WHEN (V "cp" >=? 2147483648) ("cp" ::= V "cp" - 4294967296)) ;;
                          ("$v" ::= V "cp" - 65536 ;;
                           "$a" ::= V "cp_cell" + 0 ;;
                           ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
                           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                           SKIP) ;;
                          (("$a" ::= V "cp_cell" + 0 ;;
                            ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
                            "cp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                           WHEN (V "cp" >=? 2147483648) ("cp" ::= V "cp" - 4294967296)) ;;
                          "hi" ::= BV.bor 32 55296 (BV.lshr 32 (BV.band 32 (V "cp") 1047552) 10) ;;
                          (("$a" ::= V "cp_cell" + 0 ;;
                            ASSERT (V "cp_cell$b" <=? V "cp_cell" + 0 &&? V "cp_cell" + 0 + 4 <=? V "cp_cell$e") ;;
                            "cp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                           WHEN (V "cp" >=? 2147483648) ("cp" ::= V "cp" - 4294967296)) ;;
                          "lo" ::= BV.bor 32 56320 (BV.band 32 (V "cp") 1023) ;;
                          CALL "fmt_hex" [V "seq" + 0, V "seq$b", V "seq$e", 13, 2, V "hi", V "lo"] ;;
                          "elen" ::= 12) ;;
                        "esc" ::= V "seq" + 0 ;;
                        "esc$b" ::= V "seq$b" ;;
                        "esc$e" ::= V "seq$e"))))))))) ;;
       IF (V "tag" ==? 1) (
         CALL "sink_capped" [V "esc" + 0, V "esc$b", V "esc$e", V "elen", V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
         "r" ::= G "ret_sink_capped") (
         CALL "sink_acc" [V "esc" + 0, V "esc$b", V "esc$e", V "elen", V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
         "r" ::= G "ret_sink_acc") ;;
       WHEN (V "r" !=? 0) (
         G "ret_emit_quoted" ::= -1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("head" ::= V "fin" + 0 ;;
        "head$b" ::= V "fin$b" ;;
        "head$e" ::= V "fin$e") ;;
       "pos" ::= V "fin" + 0 ;;
       "pos$b" ::= V "fin$b" ;;
       "pos$e" ::= V "fin$e")) ;;
   IF (V "tag" ==? 1) (
     CALL "sink_capped" [G "s_quote" + 0, G "s_quote$b", G "s_quote$e", 1, V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
     "r" ::= G "ret_sink_capped") (
     CALL "sink_acc" [G "s_quote" + 0, G "s_quote$b", G "s_quote$e", 1, V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
     "r" ::= G "ret_sink_acc") ;;
   G "ret_emit_quoted" ::= V "r" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- The quoted writer `emit_quoted` of the library code on the input after its
first byte `b`, into the capped sink (tag 1): `opts` has `0x400` when
`b & 1` and `0x40` when `b & 2`; the sink's data is a zeroed heap object of
`(b >> 2) * 2` bytes, its context a 24-byte stack object. An empty input
stops before the call (`h_short`). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_put_code" : GVar), ("ret_lead_len" : GVar), ("ret_check_seq" : GVar), ("ret_check_chars" : GVar), ("ret_next_code" : GVar), ("ret_next_code$b" : GVar), ("ret_next_code$e" : GVar), ("g_resize" : GVar), ("ret_acc_init" : GVar), ("ret_acc_put" : GVar), ("ret_acc_put1" : GVar), ("ret_acc_pop" : GVar), ("ret_mem_get" : GVar), ("ret_mem_get$b" : GVar), ("ret_mem_get$e" : GVar), ("ret_mem_resize" : GVar), ("ret_mem_resize$b" : GVar), ("ret_mem_resize$e" : GVar), ("ret_sink_capped" : GVar), ("ret_sink_acc" : GVar), ("ret_fmt_hex" : GVar), ("ret_emit_quoted" : GVar), ("s_quote" : GVar), ("s_quote$b" : GVar), ("s_quote$e" : GVar), ("s_bslash" : GVar), ("s_bslash$b" : GVar), ("s_bslash$e" : GVar), ("s_dquote" : GVar), ("s_dquote$b" : GVar), ("s_dquote$e" : GVar), ("s_bs" : GVar), ("s_bs$b" : GVar), ("s_bs$e" : GVar), ("s_ff" : GVar), ("s_ff$b" : GVar), ("s_ff$e" : GVar), ("s_nl" : GVar), ("s_nl$b" : GVar), ("s_nl$e" : GVar), ("s_cr" : GVar), ("s_cr$b" : GVar), ("s_cr$e" : GVar), ("s_tab" : GVar), ("s_tab$b" : GVar), ("s_tab$e" : GVar), ("s_slash" : GVar), ("s_slash$b" : GVar), ("s_slash$e" : GVar), ("h_short" : GVar), ("h_r" : GVar), ("h_data" : GVar), ("h_data$b" : GVar), ("h_data$e" : GVar), ("h_ctx" : GVar), ("h_ctx$b" : GVar), ("h_ctx$e" : GVar)]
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
    (("main", proc [] ["b", "opts", "size", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("lead_len", proc ["b"] ["u", "$a", "$v"] lead_lenBody) : PName × Proc),
    (("check_seq", proc ["buf", "buf$b", "buf$e", "size", "cp", "cp$b", "cp$e"] ["i", "value", "u", "$a", "$v"] check_seqBody) : PName × Proc),
    (("next_code", proc ["buf", "buf$b", "buf$e", "avail", "cp", "cp$b", "cp$e"] ["count", "c", "vp", "vp$b", "vp$e", "$a", "$v", "$sp"] next_codeBody) : PName × Proc),
    (("mem_get", proc ["k"] ["$a", "$v"] mem_getBody) : PName × Proc),
    (("mem_resize", proc ["p", "p$b", "p$e", "cur_k", "k"] ["m", "q", "q$b", "q$e", "$a", "$v"] mem_resizeBody) : PName × Proc),
    (("acc_init", proc ["a", "a$b", "a$e"] ["k", "d", "d$b", "d$e", "$a", "$v"] acc_initBody) : PName × Proc),
    (("acc_put", proc ["a", "a$b", "a$e", "src", "src$b", "src$e", "k"] ["cap", "used", "x", "y", "nk", "d", "d$b", "d$e", "nd", "nd$b", "nd$e", "$a", "$v"] acc_putBody) : PName × Proc),
    (("sink_capped", proc ["src", "src$b", "src$e", "k", "ctx", "ctx$b", "ctx$e"] ["used", "cap", "d", "d$b", "d$e", "$a", "$v"] sink_cappedBody) : PName × Proc),
    (("sink_acc", proc ["src", "src$b", "src$e", "k", "ctx", "ctx$b", "ctx$e"] ["$a", "$v"] sink_accBody) : PName × Proc),
    (("fmt_hex", proc ["s", "s$b", "s$e", "size", "cnt", "a", "b"] ["k", "nd", "dg", "$a", "$v"] fmt_hexBody) : PName × Proc),
    (("emit_quoted", proc ["head", "head$b", "head$e", "len", "tag", "ctx", "ctx$b", "ctx$e", "opts"] [("r" : Var), ("cp" : Var), ("elen" : Var), ("hi" : Var), ("lo" : Var), ("go" : Var), ("scan" : Var), ("cp_cell" : Var), ("cp_cell$b" : Var), ("cp_cell$e" : Var), ("seq" : Var), ("seq$b" : Var), ("seq$e" : Var), ("pos" : Var), ("pos$b" : Var), ("pos$e" : Var), ("fin" : Var), ("fin$b" : Var), ("fin$e" : Var), ("stop" : Var), ("stop$b" : Var), ("stop$e" : Var), ("esc" : Var), ("esc$b" : Var), ("esc$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] emit_quotedBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T641
