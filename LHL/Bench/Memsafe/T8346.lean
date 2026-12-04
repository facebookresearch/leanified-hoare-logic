/-
  memsafe benchmark `memsafe_8346`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8346Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND BSD-2-Clause AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8346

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
  (CALL "galloc" [17] ;;
   (G "g_xd" ::= G "ret_galloc" + 0 ;;
    G "g_xd$b" ::= G "ret_galloc$b" ;;
    G "g_xd$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_xd" + 0 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 0 &&? G "g_xd" + 0 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_xd" + 1 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 1 &&? G "g_xd" + 1 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 50 ;;
    "$a" ::= G "g_xd" + 2 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 2 &&? G "g_xd" + 2 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 51 ;;
    "$a" ::= G "g_xd" + 3 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 3 &&? G "g_xd" + 3 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 52 ;;
    "$a" ::= G "g_xd" + 4 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 4 &&? G "g_xd" + 4 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 53 ;;
    "$a" ::= G "g_xd" + 5 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 5 &&? G "g_xd" + 5 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 54 ;;
    "$a" ::= G "g_xd" + 6 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 6 &&? G "g_xd" + 6 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 55 ;;
    "$a" ::= G "g_xd" + 7 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 7 &&? G "g_xd" + 7 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 56 ;;
    "$a" ::= G "g_xd" + 8 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 8 &&? G "g_xd" + 8 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 57 ;;
    "$a" ::= G "g_xd" + 9 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 9 &&? G "g_xd" + 9 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_xd" + 10 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 10 &&? G "g_xd" + 10 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 98 ;;
    "$a" ::= G "g_xd" + 11 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 11 &&? G "g_xd" + 11 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 99 ;;
    "$a" ::= G "g_xd" + 12 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 12 &&? G "g_xd" + 12 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 100 ;;
    "$a" ::= G "g_xd" + 13 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 13 &&? G "g_xd" + 13 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 101 ;;
    "$a" ::= G "g_xd" + 14 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 14 &&? G "g_xd" + 14 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 102 ;;
    "$a" ::= G "g_xd" + 15 ;;
    ASSERT (G "g_xd$b" <=? G "g_xd" + 15 &&? G "g_xd" + 15 + 1 <=? G "g_xd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  (CALL "galloc" [11] ;;
   (G "g_dg" ::= G "ret_galloc" + 0 ;;
    G "g_dg$b" ::= G "ret_galloc$b" ;;
    G "g_dg$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_dg" + 0 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 0 &&? G "g_dg" + 0 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 49 ;;
    "$a" ::= G "g_dg" + 1 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 1 &&? G "g_dg" + 1 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 50 ;;
    "$a" ::= G "g_dg" + 2 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 2 &&? G "g_dg" + 2 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 51 ;;
    "$a" ::= G "g_dg" + 3 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 3 &&? G "g_dg" + 3 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 52 ;;
    "$a" ::= G "g_dg" + 4 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 4 &&? G "g_dg" + 4 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 53 ;;
    "$a" ::= G "g_dg" + 5 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 5 &&? G "g_dg" + 5 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 54 ;;
    "$a" ::= G "g_dg" + 6 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 6 &&? G "g_dg" + 6 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 55 ;;
    "$a" ::= G "g_dg" + 7 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 7 &&? G "g_dg" + 7 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 56 ;;
    "$a" ::= G "g_dg" + 8 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 8 &&? G "g_dg" + 8 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 57 ;;
    "$a" ::= G "g_dg" + 9 ;;
    ASSERT (G "g_dg$b" <=? G "g_dg" + 9 &&? G "g_dg" + 9 + 1 <=? G "g_dg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_k" ::= V "x" % 8 ;;
    IF (V "x" >=? 128) ("af" ::= 10) ("af" ::= 2) ;;
    CALL "star_buf" [G "h_k"] ;;
    (G "h_d" ::= G "ret_star_buf" + 0 ;;
     G "h_d$b" ::= G "ret_star_buf$b" ;;
     G "h_d$e" ::= G "ret_star_buf$e") ;;
    CALL "make_text" [G "$in" + 1, G "$in$b", G "$in$e", G "$n" - 1] ;;
    (G "h_s" ::= G "ret_make_text" + 0 ;;
     G "h_s$b" ::= G "ret_make_text$b" ;;
     G "h_s$e" ::= G "ret_make_text$e") ;;
    IF (G "h_d" ==? 0 ||? G "h_s" ==? 0) (
      G "h_nomem" ::= 1) (
      CALL "net_parse" [V "af", G "h_s" + 0, G "h_s$b", G "h_s$e", G "h_d" + 0, G "h_d$b", G "h_d$e", G "h_k"] ;;
      G "h_r" ::= G "ret_net_parse"))

def net_parseBody : Cmd :=
  IF (V "af" ==? 2) (
    CALL "net_parse4" [V "s" + 0, V "s$b", V "s$e", V "d" + 0, V "d$b", V "d$e", V "size"] ;;
    G "ret_net_parse" ::= G "ret_net_parse4" ;;
    RET) (
    G "last_err" ::= 97 ;;
    G "ret_net_parse" ::= -1 ;;
    RET)

def net_parse4Body : Cmd :=
  ("od" ::= V "d" + 0 ;;
   "od$b" ::= V "d$b" ;;
   "od$e" ::= V "d$e") ;;
  (("$a" ::= V "s" + 0 ;;
    ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
    "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
  ("s" ::= V "s" + 1 ;;
   "s$b" ::= V "s$b" ;;
   "s$e" ::= V "s$e") ;;
  "go" ::= 0 ;;
  WHEN (V "ch" ==? 48) (
    (("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "y" >=? 128) ("y" ::= V "y" - 256)) ;;
    WHEN (V "y" ==? 120 ||? V "y" ==? 88) (
      (("$a" ::= V "s" + 1 ;;
        ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "y" >=? 128) ("y" ::= V "y" - 256)) ;;
      (CALL "ascii_char" [V "y"] ;;
       "x" ::= G "ret_ascii_char") ;;
      WHEN (V "x" !=? 0) (
        (("$a" ::= V "s" + 1 ;;
          ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "y" >=? 128) ("y" ::= V "y" - 256)) ;;
        (CALL "hex_char" [V "y"] ;;
         "x" ::= G "ret_hex_char") ;;
        WHEN (V "x" !=? 0) ("go" ::= 1)))) ;;
  IF (V "go" ==? 1) (
    WHEN (V "size" <=? 0) (
      G "last_err" ::= 90 ;;
      G "ret_net_parse4" ::= -1 ;;
      RET) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "d" + 0 ;;
     ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "half" ::= 0 ;;
    ("s" ::= V "s" + 1 ;;
     "s$b" ::= V "s$b" ;;
     "s$e" ::= V "s$e") ;;
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1) (
      (("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
      ("s" ::= V "s" + 1 ;;
       "s$b" ::= V "s$b" ;;
       "s$e" ::= V "s$e") ;;
      "go" ::= 0 ;;
      WHEN (V "ch" !=? 0) (
        (CALL "ascii_char" [V "ch"] ;;
         "x" ::= G "ret_ascii_char") ;;
        WHEN (V "x" !=? 0) (
          (CALL "hex_char" [V "ch"] ;;
           "x" ::= G "ret_hex_char") ;;
          WHEN (V "x" !=? 0) ("go" ::= 1))) ;;
      WHEN (V "go" ==? 1) (
        (CALL "upper_char" [V "ch"] ;;
         "x" ::= G "ret_upper_char") ;;
        WHEN (V "x" !=? 0) (
          (CALL "lower_of" [V "ch"] ;;
           "x" ::= G "ret_lower_of") ;;
          "ch" ::= V "x") ;;
        (CALL "seek_char" [G "g_xd" + 0, G "g_xd$b", G "g_xd$e", V "ch"] ;;
         "n" ::= G "ret_seek_char" - G "g_xd") ;;
        ("$a" ::= V "d" + 0 ;;
         ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= BV.bor 32 (V "y") (V "n") ;;
         "$a" ::= V "d" + 0 ;;
         ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "t" ::= V "half" ;;
        "half" ::= V "half" + 1 ;;
        IF (V "t" ==? 0) (
          ("$a" ::= V "d" + 0 ;;
           ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
           "y" ::= A "mem" (V "$a") + 256 * 0) ;;
          "$v" ::= BV.shl 32 (V "y") 4 ;;
          "$a" ::= V "d" + 0 ;;
          ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) (
          "t" ::= V "size" ;;
          "size" ::= BV.sub 64 (V "size") 1 ;;
          IF (V "t" >? 0) (
            ("d" ::= V "d" + 1 ;;
             "d$b" ::= V "d$b" ;;
             "d$e" ::= V "d$e") ;;
            ("$v" ::= 0 ;;
             "$a" ::= V "d" + 0 ;;
             ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "half" ::= 0) (
            G "last_err" ::= 90 ;;
            G "ret_net_parse4" ::= -1 ;;
            RET)))) ;;
    WHEN (V "half" !=? 0) ("size" ::= BV.sub 64 (V "size") 1)) (
    (CALL "ascii_char" [V "ch"] ;;
     "x" ::= G "ret_ascii_char") ;;
    "go" ::= 0 ;;
    WHEN (V "x" !=? 0) (
      (CALL "digit_char" [V "ch"] ;;
       "x" ::= G "ret_digit_char") ;;
      WHEN (V "x" !=? 0) ("go" ::= 1)) ;;
    IF (V "go" ==? 1) (
      "go" ::= 1 ;;
      WHILE (V "go" ==? 1) (
        "tmp" ::= 0 ;;
        "y" ::= 1 ;;
        WHILE (V "y" ==? 1) (
          (CALL "seek_char" [G "g_dg" + 0, G "g_dg$b", G "g_dg$e", V "ch"] ;;
           "n" ::= G "ret_seek_char" - G "g_dg") ;;
          "tmp" ::= V "tmp" * 10 ;;
          "tmp" ::= V "tmp" + V "n" ;;
          WHEN (V "tmp" >? 255) (
            G "last_err" ::= 2 ;;
            G "ret_net_parse4" ::= -1 ;;
            RET) ;;
          (("$a" ::= V "s" + 0 ;;
            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
            "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
          ("s" ::= V "s" + 1 ;;
           "s$b" ::= V "s$b" ;;
           "s$e" ::= V "s$e") ;;
          "y" ::= 0 ;;
          WHEN (V "ch" !=? 0) (
            (CALL "ascii_char" [V "ch"] ;;
             "x" ::= G "ret_ascii_char") ;;
            WHEN (V "x" !=? 0) (
              (CALL "digit_char" [V "ch"] ;;
               "x" ::= G "ret_digit_char") ;;
              WHEN (V "x" !=? 0) ("y" ::= 1)))) ;;
        "t" ::= V "size" ;;
        "size" ::= BV.sub 64 (V "size") 1 ;;
        WHEN (V "t" <=? 0) (
          G "last_err" ::= 90 ;;
          G "ret_net_parse4" ::= -1 ;;
          RET) ;;
        ("$v" ::= BV.cast 8 (V "tmp") ;;
         "$a" ::= V "d" + 0 ;;
         ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("d" ::= V "d" + 1 ;;
         "d$b" ::= V "d$b" ;;
         "d$e" ::= V "d$e") ;;
        IF (V "ch" ==? 0 ||? V "ch" ==? 47) (
          "go" ::= 0) (
          WHEN (V "ch" !=? 46) (
            G "last_err" ::= 2 ;;
            G "ret_net_parse4" ::= -1 ;;
            RET) ;;
          (("$a" ::= V "s" + 0 ;;
            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
            "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
          ("s" ::= V "s" + 1 ;;
           "s$b" ::= V "s$b" ;;
           "s$e" ::= V "s$e") ;;
          (CALL "ascii_char" [V "ch"] ;;
           "x" ::= G "ret_ascii_char") ;;
          WHEN (V "x" ==? 0) (
            G "last_err" ::= 2 ;;
            G "ret_net_parse4" ::= -1 ;;
            RET) ;;
          (CALL "digit_char" [V "ch"] ;;
           "x" ::= G "ret_digit_char") ;;
          WHEN (V "x" ==? 0) (
            G "last_err" ::= 2 ;;
            G "ret_net_parse4" ::= -1 ;;
            RET)))) (
      G "last_err" ::= 2 ;;
      G "ret_net_parse4" ::= -1 ;;
      RET)) ;;
  "bits" ::= -1 ;;
  "go" ::= 0 ;;
  WHEN (V "ch" ==? 47) (
    (("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "y" >=? 128) ("y" ::= V "y" - 256)) ;;
    (CALL "ascii_char" [V "y"] ;;
     "x" ::= G "ret_ascii_char") ;;
    WHEN (V "x" !=? 0) (
      (("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "y" >=? 128) ("y" ::= V "y" - 256)) ;;
      (CALL "digit_char" [V "y"] ;;
       "x" ::= G "ret_digit_char") ;;
      WHEN (V "x" !=? 0 &&? V "od" <? V "d") ("go" ::= 1))) ;;
  WHEN (V "go" ==? 1) (
    (("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
      "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
    ("s" ::= V "s" + 1 ;;
     "s$b" ::= V "s$b" ;;
     "s$e" ::= V "s$e") ;;
    "bits" ::= 0 ;;
    "y" ::= 1 ;;
    WHILE (V "y" ==? 1) (
      (CALL "seek_char" [G "g_dg" + 0, G "g_dg$b", G "g_dg$e", V "ch"] ;;
       "n" ::= G "ret_seek_char" - G "g_dg") ;;
      "bits" ::= BV.cast 32 (V "bits" * 10) ;;
      WHEN (V "bits" >=? 2147483648) ("bits" ::= V "bits" - 4294967296) ;;
      "bits" ::= BV.cast 32 (V "bits" + V "n") ;;
      WHEN (V "bits" >=? 2147483648) ("bits" ::= V "bits" - 4294967296) ;;
      (("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
      ("s" ::= V "s" + 1 ;;
       "s$b" ::= V "s$b" ;;
       "s$e" ::= V "s$e") ;;
      "y" ::= 0 ;;
      WHEN (V "ch" !=? 0) (
        (CALL "ascii_char" [V "ch"] ;;
         "x" ::= G "ret_ascii_char") ;;
        WHEN (V "x" !=? 0) (
          (CALL "digit_char" [V "ch"] ;;
           "x" ::= G "ret_digit_char") ;;
          WHEN (V "x" !=? 0) ("y" ::= 1)))) ;;
    WHEN (V "ch" !=? 0) (
      G "last_err" ::= 2 ;;
      G "ret_net_parse4" ::= -1 ;;
      RET) ;;
    WHEN (V "bits" >? 32) (
      G "last_err" ::= 90 ;;
      G "ret_net_parse4" ::= -1 ;;
      RET)) ;;
  WHEN (V "ch" !=? 0) (
    G "last_err" ::= 2 ;;
    G "ret_net_parse4" ::= -1 ;;
    RET) ;;
  WHEN (V "d" ==? V "od") (
    G "last_err" ::= 2 ;;
    G "ret_net_parse4" ::= -1 ;;
    RET) ;;
  WHEN (V "bits" ==? -1) (
    ("$a" ::= V "od" + 0 ;;
     ASSERT (V "od$b" <=? V "od" + 0 &&? V "od" + 0 + 1 <=? V "od$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "y" >=? 240) (
      "bits" ::= 32) (
      ("$a" ::= V "od" + 0 ;;
       ASSERT (V "od$b" <=? V "od" + 0 &&? V "od" + 0 + 1 <=? V "od$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "y" >=? 224) (
        "bits" ::= 4) (
        ("$a" ::= V "od" + 0 ;;
         ASSERT (V "od$b" <=? V "od" + 0 &&? V "od" + 0 + 1 <=? V "od$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "y" >=? 192) (
          "bits" ::= 24) (
          ("$a" ::= V "od" + 0 ;;
           ASSERT (V "od$b" <=? V "od" + 0 &&? V "od" + 0 + 1 <=? V "od$e") ;;
           "y" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "y" >=? 128) ("bits" ::= 16) ("bits" ::= 8)))) ;;
    WHEN (V "bits" <? (V "d" - V "od") * 8) ("bits" ::= (V "d" - V "od") * 8)) ;;
  WHILE ((V "d" - V "od") * 8 <? V "bits") (
    "t" ::= V "size" ;;
    "size" ::= BV.sub 64 (V "size") 1 ;;
    WHEN (V "t" <=? 0) (
      G "last_err" ::= 90 ;;
      G "ret_net_parse4" ::= -1 ;;
      RET) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "d" + 0 ;;
     ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "d" ::= V "d" + 1 ;;
    "d$b" ::= V "d$b" ;;
    "d$e" ::= V "d$e") ;;
  G "ret_net_parse4" ::= V "bits" ;;
  RET

def digit_charBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57) (
    G "ret_digit_char" ::= 1 ;;
    RET) (
    G "ret_digit_char" ::= 0 ;;
    RET)

def hex_charBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57 ||? V "c" >=? 97 &&? V "c" <=? 102 ||? V "c" >=? 65 &&? V "c" <=? 70) (
    G "ret_hex_char" ::= 1 ;;
    RET) (
    G "ret_hex_char" ::= 0 ;;
    RET)

def upper_charBody : Cmd :=
  IF (V "c" >=? 65 &&? V "c" <=? 90) (
    G "ret_upper_char" ::= 1 ;;
    RET) (
    G "ret_upper_char" ::= 0 ;;
    RET)

def ascii_charBody : Cmd :=
  IF (V "c" >=? 0 &&? V "c" <=? 127) (
    G "ret_ascii_char" ::= 1 ;;
    RET) (
    G "ret_ascii_char" ::= 0 ;;
    RET)

def lower_ofBody : Cmd :=
  IF (V "c" >=? 65 &&? V "c" <=? 90) (
    G "ret_lower_of" ::= V "c" + 32 ;;
    RET) (
    G "ret_lower_of" ::= V "c" ;;
    RET)

def seek_charBody : Cmd :=
  "c" ::= BV.cast 8 (V "c") ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "x" !=? V "c") (
    WHEN (V "x" ==? 0) (
      (G "ret_seek_char" ::= 0 ;;
       G "ret_seek_char$b" ::= 0 ;;
       G "ret_seek_char$e" ::= 0) ;;
      RET) ;;
    ("s" ::= V "s" + 1 ;;
     "s$b" ::= V "s$b" ;;
     "s$e" ::= V "s$e") ;;
    "$a" ::= V "s" + 0 ;;
    ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  (G "ret_seek_char" ::= V "s" + 0 ;;
   G "ret_seek_char$b" ::= V "s$b" ;;
   G "ret_seek_char$e" ::= V "s$e") ;;
  RET

def make_textBody : Cmd :=
  CALL "malloc" [BV.add 64 (V "k") 1] ;;
  ("t" ::= G "ret_malloc" + 0 ;;
   "t$b" ::= G "ret_malloc$b" ;;
   "t$e" ::= G "ret_malloc$e") ;;
  WHEN (V "t" ==? 0) (
    (G "ret_make_text" ::= 0 ;;
     G "ret_make_text$b" ::= 0 ;;
     G "ret_make_text$e" ::= 0) ;;
    RET) ;;
  CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "p" + 0, V "p$b", V "p$e", V "k"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "t" + V "k" ;;
   ASSERT (V "t$b" <=? V "t" + V "k" &&? V "t" + V "k" + 1 <=? V "t$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_make_text" ::= V "t" + 0 ;;
   G "ret_make_text$b" ::= V "t$b" ;;
   G "ret_make_text$e" ::= V "t$e") ;;
  RET

def star_bufBody : Cmd :=
  CALL "malloc" [V "size"] ;;
  ("b" ::= G "ret_malloc" + 0 ;;
   "b$b" ::= G "ret_malloc$b" ;;
   "b$e" ::= G "ret_malloc$e") ;;
  WHEN (V "b" ==? 0) (
    (G "ret_star_buf" ::= 0 ;;
     G "ret_star_buf$b" ::= 0 ;;
     G "ret_star_buf$e" ::= 0) ;;
    RET) ;;
  CALL "memset" [V "b" + 0, V "b$b", V "b$e", 42, V "size"] ;;
  (G "ret_star_buf" ::= V "b" + 0 ;;
   G "ret_star_buf$b" ::= V "b$b" ;;
   G "ret_star_buf$e" ::= V "b$e") ;;
  RET

/-- Parsing a four-byte network number with an optional prefix length into bytes
(`net_parse`, `net_parse4`). The harness: a destination size `in[0] % 8`,
the address family from the top bit of `in[0]` (bit set: one the parser does
not handle); a destination of exactly that many bytes, all 0x2a, and the
text a 0-terminated copy of the rest of the input; then one call. The two
digit strings the parser looks characters up in are zeroed global objects
filled with their characters. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_net_parse" : GVar), ("ret_net_parse4" : GVar), ("g_xd" : GVar), ("g_xd$b" : GVar), ("g_xd$e" : GVar), ("g_dg" : GVar), ("g_dg$b" : GVar), ("g_dg$e" : GVar), ("ret_digit_char" : GVar), ("ret_hex_char" : GVar), ("ret_upper_char" : GVar), ("ret_graph_char" : GVar), ("ret_ascii_char" : GVar), ("ret_lower_of" : GVar), ("ret_text_order" : GVar), ("ret_text_order_n" : GVar), ("last_err" : GVar), ("ret_seek_char" : GVar), ("ret_seek_char$b" : GVar), ("ret_seek_char$e" : GVar), ("ret_grow_array" : GVar), ("ret_grow_array$b" : GVar), ("ret_grow_array$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("ret_star_buf" : GVar), ("ret_star_buf$b" : GVar), ("ret_star_buf$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("h_k" : GVar), ("h_a" : GVar), ("h_x" : GVar)]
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
    (("main", proc [] ["x", "af", "$a", "$v"] mainBody) : PName × Proc),
    (("net_parse", proc ["af", "s", "s$b", "s$e", "d", "d$b", "d$e", "size"] ["$a", "$v"] net_parseBody) : PName × Proc),
    (("net_parse4", proc ["s", "s$b", "s$e", "d", "d$b", "d$e", "size"] ["od", "od$b", "od$e", "n", "ch", "tmp", "half", "bits", "x", "y", "t", "go", "$a", "$v"] net_parse4Body) : PName × Proc),
    (("digit_char", proc ["c"] ["$a", "$v"] digit_charBody) : PName × Proc),
    (("hex_char", proc ["c"] ["$a", "$v"] hex_charBody) : PName × Proc),
    (("upper_char", proc ["c"] ["$a", "$v"] upper_charBody) : PName × Proc),
    (("ascii_char", proc ["c"] ["$a", "$v"] ascii_charBody) : PName × Proc),
    (("lower_of", proc ["c"] ["$a", "$v"] lower_ofBody) : PName × Proc),
    (("seek_char", proc ["s", "s$b", "s$e", "c"] ["x", "$a", "$v"] seek_charBody) : PName × Proc),
    (("make_text", proc ["p", "p$b", "p$e", "k"] ["t", "t$b", "t$e", "$a", "$v"] make_textBody) : PName × Proc),
    (("star_buf", proc ["size"] ["b", "b$b", "b$e", "$a", "$v"] star_bufBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T8346
