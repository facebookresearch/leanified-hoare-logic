/-
  memsafe benchmark `memsafe_8180`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8180Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8180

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
  CALL "calloc" [9, 8] ;;
  ("names" ::= G "ret_calloc" + 0 ;;
   "names$b" ::= G "ret_calloc$b" ;;
   "names$e" ::= G "ret_calloc$e") ;;
  "k" ::= 0 ;;
  "start" ::= 0 ;;
  "pos" ::= 0 ;;
  WHILE (V "pos" <=? G "$n" &&? V "k" <? 8) (
    "sep" ::= 0 ;;
    IF (V "pos" ==? G "$n") (
      "sep" ::= 1) (
      ("$a" ::= G "$in" + V "pos" ;;
       ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" ==? 44) ("sep" ::= 1)) ;;
    WHEN (V "sep" ==? 1) (
      CALL "malloc" [V "pos" - V "start" + 1] ;;
      ("nm" ::= G "ret_malloc" + 0 ;;
       "nm$b" ::= G "ret_malloc$b" ;;
       "nm$e" ::= G "ret_malloc$e") ;;
      ("x" ::= G "$in" + V "start" ;;
       "x$b" ::= G "$in$b" ;;
       "x$e" ::= G "$in$e") ;;
      CALL "memcpy" [V "nm" + 0, V "nm$b", V "nm$e", V "x" + 0, V "x$b", V "x$e", V "pos" - V "start"] ;;
      ("$v" ::= 0 ;;
       "$a" ::= V "nm" + (V "pos" - V "start") ;;
       ASSERT (V "nm$b" <=? V "nm" + (V "pos" - V "start") &&? V "nm" + (V "pos" - V "start") + 1 <=? V "nm$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= V "nm" ;;
       "$a" ::= V "names" + 8 * V "k" ;;
       ASSERT (V "names$b" <=? V "names" + 8 * V "k" &&? V "names" + 8 * V "k" + 8 <=? V "names$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "nm$b" ;;
       "mend"⟦V "$a"⟧ ::= V "nm$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      "k" ::= V "k" + 1 ;;
      "start" ::= V "pos" + 1) ;;
    "pos" ::= V "pos" + 1) ;;
  "dup" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "dup" ==? 0 &&? V "i" <? V "k") (
    "j" ::= V "i" + 1 ;;
    WHILE (V "dup" ==? 0 &&? V "j" <? V "k") (
      ("$a" ::= V "names" + 8 * V "i" ;;
       ASSERT (V "names$b" <=? V "names" + 8 * V "i" &&? V "names" + 8 * V "i" + 8 <=? V "names$e") ;;
       "a" ::= A "mem" (V "$a") ;;
       "a$b" ::= A "mbase" (V "$a") ;;
       "a$e" ::= A "mend" (V "$a")) ;;
      CALL "norm_len" [V "a" + 0, V "a$b", V "a$e"] ;;
      "la" ::= G "ret_norm_len" ;;
      ("$a" ::= V "names" + 8 * V "j" ;;
       ASSERT (V "names$b" <=? V "names" + 8 * V "j" &&? V "names" + 8 * V "j" + 8 <=? V "names$e") ;;
       "b" ::= A "mem" (V "$a") ;;
       "b$b" ::= A "mbase" (V "$a") ;;
       "b$e" ::= A "mend" (V "$a")) ;;
      CALL "norm_len" [V "b" + 0, V "b$b", V "b$e"] ;;
      "lb" ::= G "ret_norm_len" ;;
      WHEN (V "la" ==? V "lb") (
        ("$a" ::= V "names" + 8 * V "i" ;;
         ASSERT (V "names$b" <=? V "names" + 8 * V "i" &&? V "names" + 8 * V "i" + 8 <=? V "names$e") ;;
         "a" ::= A "mem" (V "$a") ;;
         "a$b" ::= A "mbase" (V "$a") ;;
         "a$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "names" + 8 * V "j" ;;
         ASSERT (V "names$b" <=? V "names" + 8 * V "j" &&? V "names" + 8 * V "j" + 8 <=? V "names$e") ;;
         "b" ::= A "mem" (V "$a") ;;
         "b$b" ::= A "mbase" (V "$a") ;;
         "b$e" ::= A "mend" (V "$a")) ;;
        CALL "memcmp" [V "a" + 0, V "a$b", V "a$e", V "b" + 0, V "b$b", V "b$e", V "la"] ;;
        WHEN (G "ret_memcmp" ==? 0) ("dup" ::= 1)) ;;
      "j" ::= V "j" + 1) ;;
    "i" ::= V "i" + 1) ;;
  IF (V "dup" ==? 1) (
    G "h_kind" ::= 0) (
    G "h_kind" ::= 1 ;;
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
    CALL "search_option" [V "s" + 0, V "s$b", V "s$e", V "names" + 0, V "names$b", V "names$e"] ;;
    G "h_r" ::= G "ret_search_option")

def norm_lenBody : Cmd :=
  CALL "strlen" [V "a" + 0, V "a$b", V "a$e"] ;;
  "k" ::= G "ret_strlen" ;;
  WHEN (V "k" !=? 0) (
    ("$a" ::= V "a" + (V "k" - 1) ;;
     ASSERT (V "a$b" <=? V "a" + (V "k" - 1) &&? V "a" + (V "k" - 1) + 1 <=? V "a$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" ==? 46) (
      G "ret_norm_len" ::= V "k" - 1 ;;
      RET)) ;;
  G "ret_norm_len" ::= V "k" ;;
  RET

def search_optionBody : Cmd :=
  "need" ::= 0 ;;
  "num" ::= 0 ;;
  ("$a" ::= V "names" + 0 ;;
   ASSERT (V "names$b" <=? V "names" + 0 &&? V "names" + 0 + 8 <=? V "names$e") ;;
   "nm" ::= A "mem" (V "$a") ;;
   "nm$b" ::= A "mbase" (V "$a") ;;
   "nm$e" ::= A "mend" (V "$a")) ;;
  WHILE (V "nm" !=? 0) (
    "num" ::= V "num" + 1 ;;
    "$a" ::= V "names" + 8 * V "num" ;;
    ASSERT (V "names$b" <=? V "names" + 8 * V "num" &&? V "names" + 8 * V "num" + 8 <=? V "names$e") ;;
    "nm" ::= A "mem" (V "$a") ;;
    "nm$b" ::= A "mbase" (V "$a") ;;
    "nm$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "num" ==? 0) (
    G "ret_search_option" ::= -2 ;;
    RET) ;;
  CALL "g_alloc" [BV.mul 64 (V "num") 40] ;;
  ("rs" ::= G "ret_g_alloc" + 0 ;;
   "rs$b" ::= G "ret_g_alloc$b" ;;
   "rs$e" ::= G "ret_g_alloc$e") ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "num") (
    ("$a" ::= V "names" + 8 * V "i" ;;
     ASSERT (V "names$b" <=? V "names" + 8 * V "i" &&? V "names" + 8 * V "i" + 8 <=? V "names$e") ;;
     "nm" ::= A "mem" (V "$a") ;;
     "nm$b" ::= A "mbase" (V "$a") ;;
     "nm$e" ::= A "mend" (V "$a")) ;;
    CALL "strlen" [V "nm" + 0, V "nm$b", V "nm$e"] ;;
    "nl" ::= G "ret_strlen" ;;
    "need" ::= BV.add 64 (V "need") (BV.add 64 (V "nl") 2) ;;
    ("d" ::= V "rs" + 40 * V "i" ;;
     "d$b" ::= V "rs$b" ;;
     "d$e" ::= V "rs$e") ;;
    ("$v" ::= V "d" ;;
     "$a" ::= V "d" + 0 ;;
     ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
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
    ("$v" ::= V "nl" ;;
     "$a" ::= V "d" + 24 ;;
     ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 8 <=? V "d$e") ;;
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
     "$a" ::= V "d" + 32 ;;
     ASSERT (V "d$b" <=? V "d" + 32 &&? V "d" + 32 + 8 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("e" ::= 0 ;;
     "e$b" ::= 0 ;;
     "e$e" ::= 0) ;;
    ("$v" ::= V "e" ;;
     "$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 8 <=? V "d$e") ;;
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
    "i" ::= V "i" + 1) ;;
  "need" ::= BV.add 64 (V "need") (BV.mul 64 (BV.udiv 64 (BV.add 64 (V "need") 254) 255) 2) ;;
  CALL "g_alloc" [V "need"] ;;
  ("res" ::= G "ret_g_alloc" + 0 ;;
   "res$b" ::= G "ret_g_alloc$b" ;;
   "res$e" ::= G "ret_g_alloc$e") ;;
  ("op" ::= V "res" + 0 ;;
   "op$b" ::= V "res$b" ;;
   "op$e" ::= V "res$e") ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "num") (
    ("d" ::= V "rs" + 40 * V "i" ;;
     "d$b" ::= V "rs$b" ;;
     "d$e" ::= V "rs$e") ;;
    ("$v" ::= V "op" ;;
     "$a" ::= V "d" + 16 ;;
     ASSERT (V "d$b" <=? V "d" + 16 &&? V "d" + 16 + 8 <=? V "d$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "op$b" ;;
     "mend"⟦V "$a"⟧ ::= V "op$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$a" ::= V "names" + 8 * V "i" ;;
     ASSERT (V "names$b" <=? V "names" + 8 * V "i" &&? V "names" + 8 * V "i" + 8 <=? V "names$e") ;;
     "nm" ::= A "mem" (V "$a") ;;
     "nm$b" ::= A "mbase" (V "$a") ;;
     "nm$e" ::= A "mend" (V "$a")) ;;
    CALL "to_labels" [V "d" + 0, V "d$b", V "d$e", V "nm" + 0, V "nm$b", V "nm$e"] ;;
    ("$a" ::= V "d" + 24 ;;
     ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 8 <=? V "d$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "l" ==? 0) (
      CALL "free" [V "rs" + 0, V "rs$b", V "rs$e"] ;;
      CALL "free" [V "res" + 0, V "res$b", V "res$e"] ;;
      G "ret_search_option" ::= -1 ;;
      RET) ;;
    ("$a" ::= V "d" + 24 ;;
     ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 8 <=? V "d$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("op" ::= V "op" + V "l" ;;
     "op$b" ::= V "op$b" ;;
     "op$e" ::= V "op$e") ;;
    "i" ::= V "i" + 1) ;;
  CALL "sort_recs" [V "rs" + 0, V "rs$b", V "rs$e", V "num"] ;;
  CALL "relink" [V "rs" + 0, V "rs$b", V "rs$e", V "num"] ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? V "num") (
    ("x" ::= V "rs" + 40 * (V "i" - 1) ;;
     "x$b" ::= V "rs$b" ;;
     "x$e" ::= V "rs$e") ;;
    ("y" ::= V "rs" + 40 * V "i" ;;
     "y$b" ::= V "rs$b" ;;
     "y$e" ::= V "rs$e") ;;
    CALL "shared_tail" [V "x" + 0, V "x$b", V "x$e", V "y" + 0, V "y$b", V "y$e"] ;;
    "cl" ::= G "ret_shared_tail" ;;
    ("$v" ::= V "cl" ;;
     "$a" ::= V "x" + 32 ;;
     ASSERT (V "x$b" <=? V "x" + 32 &&? V "x" + 32 + 8 <=? V "x$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "i" ::= V "i" + 1) ;;
  ("x" ::= V "rs" + 40 * (V "num" - 1) ;;
   "x$b" ::= V "rs$b" ;;
   "x$e" ::= V "rs$e") ;;
  CALL "make_refs" [V "rs" + 0, V "rs$b", V "rs$e", V "x" + 0, V "x$b", V "x$e", 0] ;;
  CALL "squeeze" [V "rs" + 0, V "rs$b", V "rs$e", V "num"] ;;
  "need" ::= G "ret_squeeze" ;;
  "blocks" ::= BV.udiv 64 (BV.add 64 (V "need") 254) 255 ;;
  "se" ::= V "need" ;;
  "ss" ::= BV.mul 64 (BV.sub 64 (V "blocks") 1) 255 ;;
  "ds" ::= BV.add 64 (V "ss") (BV.mul 64 (V "blocks") 2) ;;
  "need" ::= BV.add 64 (V "need") (BV.mul 64 (V "blocks") 2) ;;
  WHILE (V "blocks" !=? 0) (
    "blocks" ::= BV.sub 64 (V "blocks") 1 ;;
    "len" ::= BV.sub 64 (V "se") (V "ss") ;;
    ("x" ::= V "res" + V "ds" ;;
     "x$b" ::= V "res$b" ;;
     "x$e" ::= V "res$e") ;;
    ("y" ::= V "res" + V "ss" ;;
     "y$b" ::= V "res$b" ;;
     "y$e" ::= V "res$e") ;;
    CALL "memmove" [V "x" + 0, V "x$b", V "x$e", V "y" + 0, V "y$b", V "y$e", V "len"] ;;
    ("$v" ::= 119 ;;
     "$a" ::= V "res" + BV.sub 64 (V "ds") 2 ;;
     ASSERT (V "res$b" <=? V "res" + BV.sub 64 (V "ds") 2 &&? V "res" + BV.sub 64 (V "ds") 2 + 1 <=? V "res$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= V "len" ;;
     "$a" ::= V "res" + BV.sub 64 (V "ds") 1 ;;
     ASSERT (V "res$b" <=? V "res" + BV.sub 64 (V "ds") 1 &&? V "res" + BV.sub 64 (V "ds") 1 + 1 <=? V "res$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "se" ::= V "ss" ;;
    "ss" ::= BV.sub 64 (V "ss") 255 ;;
    "ds" ::= BV.sub 64 (V "ds") 257) ;;
  CALL "free" [V "rs" + 0, V "rs$b", V "rs$e"] ;;
  ("$v" ::= V "res" ;;
   "$a" ::= V "s" + 432 ;;
   ASSERT (V "s$b" <=? V "s" + 432 &&? V "s" + 432 + 8 <=? V "s$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "res$b" ;;
   "mend"⟦V "$a"⟧ ::= V "res$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "need" ;;
   "$a" ::= V "s" + 424 ;;
   ASSERT (V "s$b" <=? V "s" + 424 &&? V "s" + 424 + 8 <=? V "s$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_search_option" ::= 0 ;;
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

def to_labelsBody : Cmd :=
  ("$a" ::= V "cd" + 16 ;;
   ASSERT (V "cd$b" <=? V "cd" + 16 &&? V "cd" + 16 + 8 <=? V "cd$e") ;;
   "lm" ::= A "mem" (V "$a") ;;
   "lm$b" ::= A "mbase" (V "$a") ;;
   "lm$e" ::= A "mend" (V "$a")) ;;
  ("o" ::= V "lm" + 0 ;;
   "o$b" ::= V "lm$b" ;;
   "o$e" ::= V "lm$e") ;;
  "len" ::= 0 ;;
  ("$a" ::= V "cd" + 24 ;;
   ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  IF (V "l" ==? 0) (
    "$v" ::= 0 ;;
    "$a" ::= V "cd" + 24 ;;
    ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) (
    ("$a" ::= V "cd" + 24 ;;
     ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= BV.add 64 (V "l") 1 ;;
     "$a" ::= V "cd" + 24 ;;
     ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "c" ::= 1 ;;
    WHILE (V "c" !=? 0) (
      (("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
      ("s" ::= V "s" + 1 ;;
       "s$b" ::= V "s$b" ;;
       "s$e" ::= V "s$e") ;;
      IF (V "c" ==? 46 ||? V "c" ==? 0) (
        "len" ::= V "o" - V "lm" ;;
        WHEN (V "len" ==? 0 &&? V "c" ==? 46 ||? V "len" >=? 64) (
          ("$v" ::= 0 ;;
           "$a" ::= V "cd" + 24 ;;
           ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) ;;
          RET) ;;
        ("$v" ::= V "len" ;;
         "$a" ::= V "lm" + 0 ;;
         ASSERT (V "lm$b" <=? V "lm" + 0 &&? V "lm" + 0 + 1 <=? V "lm$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("o" ::= V "o" + 1 ;;
         "o$b" ::= V "o$b" ;;
         "o$e" ::= V "o$e") ;;
        "lm" ::= V "o" + 0 ;;
        "lm$b" ::= V "o$b" ;;
        "lm$e" ::= V "o$e") (
        ("o" ::= V "o" + 1 ;;
         "o$b" ::= V "o$b" ;;
         "o$e" ::= V "o$e") ;;
        "$v" ::= V "c" ;;
        "$a" ::= V "o" + 0 ;;
        ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 1 <=? V "o$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) ;;
    WHEN (V "len" !=? 0) (
      ("$v" ::= 0 ;;
       "$a" ::= V "lm" + 0 ;;
       ASSERT (V "lm$b" <=? V "lm" + 0 &&? V "lm" + 0 + 1 <=? V "lm$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= V "cd" + 24 ;;
       ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
       "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "$v" ::= BV.add 64 (V "l") 1 ;;
      "$a" ::= V "cd" + 24 ;;
      ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP))

def sort_recsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [40] ;;
    "t" ::= G "ret_alloca" + 0 ;;
    "t$b" ::= G "ret_alloca$b" ;;
    "t$e" ::= G "ret_alloca$e") ;;
   "i" ::= 1 ;;
   WHILE (V "i" <? V "n") (
     "j" ::= V "i" ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1 &&? V "j" >? 0) (
       ("x" ::= V "base" + 40 * (V "j" - 1) ;;
        "x$b" ::= V "base$b" ;;
        "x$e" ::= V "base$e") ;;
       ("y" ::= V "base" + 40 * V "j" ;;
        "y$b" ::= V "base$b" ;;
        "y$e" ::= V "base$e") ;;
       CALL "sfx_order" [V "x" + 0, V "x$b", V "x$e", V "y" + 0, V "y$b", V "y$e"] ;;
       IF (G "ret_sfx_order" >? 0) (
         CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "x" + 0, V "x$b", V "x$e", 40] ;;
         CALL "memcpy" [V "x" + 0, V "x$b", V "x$e", V "y" + 0, V "y$b", V "y$e", 40] ;;
         CALL "memcpy" [V "y" + 0, V "y$b", V "y$e", V "t" + 0, V "t$b", V "t$e", 40] ;;
         "j" ::= V "j" - 1) (
         "go" ::= 0)) ;;
     "i" ::= V "i" + 1)) ;;
  G "stk_top" ::= V "$sp"

def sfx_orderBody : Cmd :=
  ("$a" ::= V "a" + 24 ;;
   ASSERT (V "a$b" <=? V "a" + 24 &&? V "a" + 24 + 8 <=? V "a$e") ;;
   "la" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
   "lb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "sfx_same" [V "a" + 0, V "a$b", V "a$e", V "b" + 0, V "b$b", V "b$e"] ;;
  "dk" ::= G "ret_sfx_same" ;;
  ("$a" ::= V "a" + 16 ;;
   ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "p" + (V "la" - V "dk") ;;
   ASSERT (V "p$b" <=? V "p" + (V "la" - V "dk") &&? V "p" + (V "la" - V "dk") + 1 <=? V "p$e") ;;
   "ca" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "p" + (V "lb" - V "dk") ;;
   ASSERT (V "p$b" <=? V "p" + (V "lb" - V "dk") &&? V "p" + (V "lb" - V "dk") + 1 <=? V "p$e") ;;
   "cb" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "ca" <? V "cb") (
    G "ret_sfx_order" ::= -1 ;;
    RET) ;;
  WHEN (V "cb" <? V "ca") (
    G "ret_sfx_order" ::= 1 ;;
    RET) ;;
  WHEN (V "la" <? V "lb") (
    G "ret_sfx_order" ::= -1 ;;
    RET) ;;
  WHEN (V "lb" <? V "la") (
    G "ret_sfx_order" ::= 1 ;;
    RET) ;;
  G "ret_sfx_order" ::= 0 ;;
  RET

def sfx_sameBody : Cmd :=
  ("$a" ::= V "a" + 24 ;;
   ASSERT (V "a$b" <=? V "a" + 24 &&? V "a" + 24 + 8 <=? V "a$e") ;;
   "la" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "b" + 24 ;;
   ASSERT (V "b$b" <=? V "b" + 24 &&? V "b" + 24 + 8 <=? V "b$e") ;;
   "lb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "a" + 16 ;;
   ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
   "da" ::= A "mem" (V "$a") ;;
   "da$b" ::= A "mbase" (V "$a") ;;
   "da$e" ::= A "mend" (V "$a")) ;;
  ("da" ::= V "da" + V "la" ;;
   "da$b" ::= V "da$b" ;;
   "da$e" ::= V "da$e") ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "db" ::= A "mem" (V "$a") ;;
   "db$b" ::= A "mbase" (V "$a") ;;
   "db$e" ::= A "mend" (V "$a")) ;;
  ("db" ::= V "db" + V "lb" ;;
   "db$b" ::= V "db$b" ;;
   "db$e" ::= V "db$e") ;;
  IF (V "la" <? V "lb") ("lm" ::= V "la") ("lm" ::= V "lb") ;;
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "i" <? V "lm") (
    ("da" ::= V "da" + -1 ;;
     "da$b" ::= V "da$b" ;;
     "da$e" ::= V "da$e") ;;
    ("db" ::= V "db" + -1 ;;
     "db$b" ::= V "db$b" ;;
     "db$e" ::= V "db$e") ;;
    ("$a" ::= V "da" + 0 ;;
     ASSERT (V "da$b" <=? V "da" + 0 &&? V "da" + 0 + 1 <=? V "da$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "db" + 0 ;;
     ASSERT (V "db$b" <=? V "db" + 0 &&? V "db" + 0 + 1 <=? V "db$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" !=? V "y") ("go" ::= 0) ("i" ::= V "i" + 1)) ;;
  G "ret_sfx_same" ::= V "i" ;;
  RET

def relinkBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? V "n") (
    ("cur" ::= V "cd" + 40 * V "i" ;;
     "cur$b" ::= V "cd$b" ;;
     "cur$e" ::= V "cd$e") ;;
    ("nx" ::= V "cd" + 40 * V "i" ;;
     "nx$b" ::= V "cd$b" ;;
     "nx$e" ::= V "cd$e") ;;
    ("$a" ::= V "nx" + 0 ;;
     ASSERT (V "nx$b" <=? V "nx" + 0 &&? V "nx" + 0 + 8 <=? V "nx$e") ;;
     "nx" ::= A "mem" (V "$a") ;;
     "nx$b" ::= A "mbase" (V "$a") ;;
     "nx$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "cur" + 32 ;;
     ASSERT (V "cur$b" <=? V "cur" + 32 &&? V "cur" + 32 + 8 <=? V "cur$e") ;;
     "co" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHILE (V "co" ==? 0) (
      ("$a" ::= V "nx" + 0 ;;
       ASSERT (V "nx$b" <=? V "nx" + 0 &&? V "nx" + 0 + 8 <=? V "nx$e") ;;
       "tmp" ::= A "mem" (V "$a") ;;
       "tmp$b" ::= A "mbase" (V "$a") ;;
       "tmp$e" ::= A "mend" (V "$a")) ;;
      ("$v" ::= V "cur" ;;
       "$a" ::= V "nx" + 0 ;;
       ASSERT (V "nx$b" <=? V "nx" + 0 &&? V "nx" + 0 + 8 <=? V "nx$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
       "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$a" ::= V "cur" + 32 ;;
       ASSERT (V "cur$b" <=? V "cur" + 32 &&? V "cur" + 32 + 8 <=? V "cur$e") ;;
       "co" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$v" ::= BV.add 64 (V "co") 1 ;;
       "$a" ::= V "cur" + 32 ;;
       ASSERT (V "cur$b" <=? V "cur" + 32 &&? V "cur" + 32 + 8 <=? V "cur$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("cur" ::= V "nx" + 0 ;;
       "cur$b" ::= V "nx$b" ;;
       "cur$e" ::= V "nx$e") ;;
      ("nx" ::= V "tmp" + 0 ;;
       "nx$b" ::= V "tmp$b" ;;
       "nx$e" ::= V "tmp$e") ;;
      "$a" ::= V "cur" + 32 ;;
      ASSERT (V "cur$b" <=? V "cur" + 32 &&? V "cur" + 32 + 8 <=? V "cur$e") ;;
      "co" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "i" ::= V "i" + 1)

def shared_tailBody : Cmd :=
  CALL "sfx_same" [V "a" + 0, V "a$b", V "a$e", V "b" + 0, V "b$b", V "b$e"] ;;
  "dk" ::= G "ret_sfx_same" ;;
  ("$a" ::= V "a" + 16 ;;
   ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
   "fe" ::= A "mem" (V "$a") ;;
   "fe$b" ::= A "mbase" (V "$a") ;;
   "fe$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "a" + 24 ;;
   ASSERT (V "a$b" <=? V "a" + 24 &&? V "a" + 24 + 8 <=? V "a$e") ;;
   "la" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("fe" ::= V "fe" + BV.sub 64 (V "la") (V "dk") ;;
   "fe$b" ::= V "fe$b" ;;
   "fe$e" ::= V "fe$e") ;;
  ("$a" ::= V "a" + 16 ;;
   ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
   "lab" ::= A "mem" (V "$a") ;;
   "lab$b" ::= A "mbase" (V "$a") ;;
   "lab$e" ::= A "mend" (V "$a")) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "lab" + 0 ;;
     ASSERT (V "lab$b" <=? V "lab" + 0 &&? V "lab" + 0 + 1 <=? V "lab$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" !=? 0 &&? V "lab" <? V "fe") (
      ("$a" ::= V "lab" + 0 ;;
       ASSERT (V "lab$b" <=? V "lab" + 0 &&? V "lab" + 0 + 1 <=? V "lab$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "lab" ::= V "lab" + (V "x" + 1) ;;
      "lab$b" ::= V "lab$b" ;;
      "lab$e" ::= V "lab$e") (
      "go" ::= 0)) ;;
  ("$a" ::= V "a" + 24 ;;
   ASSERT (V "a$b" <=? V "a" + 24 &&? V "a" + 24 + 8 <=? V "a$e") ;;
   "la" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "a" + 16 ;;
   ASSERT (V "a$b" <=? V "a" + 16 &&? V "a" + 16 + 8 <=? V "a$e") ;;
   "st" ::= A "mem" (V "$a") ;;
   "st$b" ::= A "mbase" (V "$a") ;;
   "st$e" ::= A "mend" (V "$a")) ;;
  "res" ::= BV.sub 64 (V "la") (V "lab" - V "st") ;;
  IF (V "res" >? 2) (
    G "ret_shared_tail" ::= V "res" ;;
    RET) (
    G "ret_shared_tail" ::= 0 ;;
    RET)

def make_refsBody : Cmd :=
  ("i" ::= V "rs" + 0 ;;
   "i$b" ::= V "rs$b" ;;
   "i$e" ::= V "rs$e") ;;
  ("tg" ::= V "rs" + 0 ;;
   "tg$b" ::= V "rs$b" ;;
   "tg$e" ::= V "rs$e") ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "i" + 16 ;;
     ASSERT (V "i$b" <=? V "i" + 16 &&? V "i" + 16 + 8 <=? V "i$e") ;;
     "x" ::= A "mem" (V "$a") ;;
     "x$b" ::= A "mbase" (V "$a") ;;
     "x$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "tg" + 16 ;;
     ASSERT (V "tg$b" <=? V "tg" + 16 &&? V "tg" + 16 + 8 <=? V "tg$e") ;;
     "y" ::= A "mem" (V "$a") ;;
     "y$b" ::= A "mbase" (V "$a") ;;
     "y$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "x" <? V "y") (
      "tg" ::= V "i" + 0 ;;
      "tg$b" ::= V "i$b" ;;
      "tg$e" ::= V "i$e") ;;
    IF (V "i" !=? V "last") SKIP ("go" ::= 0) ;;
    "i" ::= V "i" + 40 ;;
    "i$b" ::= V "i$b" ;;
    "i$e" ::= V "i$e") ;;
  ("i" ::= V "rs" + 0 ;;
   "i$b" ::= V "rs$b" ;;
   "i$e" ::= V "rs$e") ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "i" !=? V "last") (
    ("$a" ::= V "i" + 32 ;;
     ASSERT (V "i$b" <=? V "i" + 32 &&? V "i" + 32 + 8 <=? V "i$e") ;;
     "co" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    IF (V "co" ==? V "depth") (
      "i" ::= V "i" + 40 ;;
      "i$b" ::= V "i$b" ;;
      "i$e" ::= V "i$e") (
      "nd" ::= 18446744073709551615 ;;
      ("gl" ::= V "i" + 0 ;;
       "gl$b" ::= V "i$b" ;;
       "gl$e" ::= V "i$e") ;;
      "g2" ::= 1 ;;
      WHILE (V "g2" ==? 1 &&? V "gl" !=? V "last") (
        ("$a" ::= V "gl" + 32 ;;
         ASSERT (V "gl$b" <=? V "gl" + 32 &&? V "gl" + 32 + 8 <=? V "gl$e") ;;
         "co" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        IF (V "co" <=? V "depth") (
          "g2" ::= 0) (
          WHEN (V "co" <? V "nd") ("nd" ::= V "co") ;;
          "gl" ::= V "gl" + 40 ;;
          "gl$b" ::= V "gl$b" ;;
          "gl$e" ::= V "gl$e")) ;;
      CALL "make_refs" [V "i" + 0, V "i$b", V "i$e", V "gl" + 0, V "gl$b", V "gl$e", V "nd"] ;;
      ("i" ::= V "gl" + 0 ;;
       "i$b" ::= V "gl$b" ;;
       "i$e" ::= V "gl$e") ;;
      IF (V "i" ==? V "last") (
        "go" ::= 0) (
        "i" ::= V "i" + 40 ;;
        "i$b" ::= V "i$b" ;;
        "i$e" ::= V "i$e"))) ;;
  WHEN (V "depth" ==? 0) RET ;;
  ("i" ::= V "rs" + 0 ;;
   "i$b" ::= V "rs$b" ;;
   "i$e" ::= V "rs$e") ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    WHEN (V "i" !=? V "tg") (
      ("$a" ::= V "i" + 8 ;;
       ASSERT (V "i$b" <=? V "i" + 8 &&? V "i" + 8 + 8 <=? V "i$e") ;;
       "rf" ::= A "mem" (V "$a") ;;
       "rf$b" ::= A "mbase" (V "$a") ;;
       "rf$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "rf" ==? 0) (
        ("$v" ::= V "tg" ;;
         "$a" ::= V "i" + 8 ;;
         ASSERT (V "i$b" <=? V "i" + 8 &&? V "i" + 8 + 8 <=? V "i$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "tg$b" ;;
         "mend"⟦V "$a"⟧ ::= V "tg$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        "$v" ::= V "depth" ;;
        "$a" ::= V "i" + 32 ;;
        ASSERT (V "i$b" <=? V "i" + 32 &&? V "i" + 32 + 8 <=? V "i$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP)) ;;
    IF (V "i" !=? V "last") SKIP ("go" ::= 0) ;;
    "i" ::= V "i" + 40 ;;
    "i$b" ::= V "i$b" ;;
    "i$e" ::= V "i$e")

def squeezeBody : Cmd :=
  ("$a" ::= V "rs" + 0 ;;
   ASSERT (V "rs$b" <=? V "rs" + 0 &&? V "rs" + 0 + 8 <=? V "rs$e") ;;
   "st" ::= A "mem" (V "$a") ;;
   "st$b" ::= A "mbase" (V "$a") ;;
   "st$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
   "st" ::= A "mem" (V "$a") ;;
   "st$b" ::= A "mbase" (V "$a") ;;
   "st$e" ::= A "mend" (V "$a")) ;;
  ("op" ::= V "st" + 0 ;;
   "op$b" ::= V "st$b" ;;
   "op$e" ::= V "st$e") ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "n") (
    ("cd" ::= V "rs" + 40 * V "i" ;;
     "cd$b" ::= V "rs$b" ;;
     "cd$e" ::= V "rs$e") ;;
    ("$a" ::= V "cd" + 0 ;;
     ASSERT (V "cd$b" <=? V "cd" + 0 &&? V "cd" + 0 + 8 <=? V "cd$e") ;;
     "cd" ::= A "mem" (V "$a") ;;
     "cd$b" ::= A "mbase" (V "$a") ;;
     "cd$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "cd" + 8 ;;
     ASSERT (V "cd$b" <=? V "cd" + 8 &&? V "cd" + 8 + 8 <=? V "cd$e") ;;
     "rd" ::= A "mem" (V "$a") ;;
     "rd$b" ::= A "mbase" (V "$a") ;;
     "rd$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "rd" !=? 0) (
      ("$a" ::= V "rd" + 16 ;;
       ASSERT (V "rd$b" <=? V "rd" + 16 &&? V "rd" + 16 + 8 <=? V "rd$e") ;;
       "rlab" ::= A "mem" (V "$a") ;;
       "rlab$b" ::= A "mbase" (V "$a") ;;
       "rlab$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "rd" + 24 ;;
       ASSERT (V "rd$b" <=? V "rd" + 24 &&? V "rd" + 24 + 8 <=? V "rd$e") ;;
       "rl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$a" ::= V "cd" + 32 ;;
       ASSERT (V "cd$b" <=? V "cd" + 32 &&? V "cd" + 32 + 8 <=? V "cd$e") ;;
       "co" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "mo" ::= BV.add 64 (V "rlab" - V "st") (BV.sub 64 (V "rl") (V "co")) ;;
      WHEN (V "mo" <? 16383) (
        ("$a" ::= V "cd" + 32 ;;
         ASSERT (V "cd$b" <=? V "cd" + 32 &&? V "cd" + 32 + 8 <=? V "cd$e") ;;
         "co" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        ("$a" ::= V "cd" + 24 ;;
         ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
         "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        ("$v" ::= BV.sub 64 (V "l") (BV.sub 64 (V "co") 2) ;;
         "$a" ::= V "cd" + 24 ;;
         ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        ("$a" ::= V "cd" + 16 ;;
         ASSERT (V "cd$b" <=? V "cd" + 16 &&? V "cd" + 16 + 8 <=? V "cd$e") ;;
         "lab" ::= A "mem" (V "$a") ;;
         "lab$b" ::= A "mbase" (V "$a") ;;
         "lab$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "cd" + 24 ;;
         ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
         "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        ("$v" ::= BV.band 64 (V "mo") 255 ;;
         "$a" ::= V "lab" + BV.sub 64 (V "l") 1 ;;
         ASSERT (V "lab$b" <=? V "lab" + BV.sub 64 (V "l") 1 &&? V "lab" + BV.sub 64 (V "l") 1 + 1 <=? V "lab$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$a" ::= V "cd" + 16 ;;
         ASSERT (V "cd$b" <=? V "cd" + 16 &&? V "cd" + 16 + 8 <=? V "cd$e") ;;
         "lab" ::= A "mem" (V "$a") ;;
         "lab$b" ::= A "mbase" (V "$a") ;;
         "lab$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "cd" + 24 ;;
         ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
         "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "$v" ::= BV.bor 64 192 (BV.lshr 64 (V "mo") 8) ;;
        "$a" ::= V "lab" + BV.sub 64 (V "l") 2 ;;
        ASSERT (V "lab$b" <=? V "lab" + BV.sub 64 (V "l") 2 &&? V "lab" + BV.sub 64 (V "l") 2 + 1 <=? V "lab$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)) ;;
    ("$a" ::= V "cd" + 16 ;;
     ASSERT (V "cd$b" <=? V "cd" + 16 &&? V "cd" + 16 + 8 <=? V "cd$e") ;;
     "lab" ::= A "mem" (V "$a") ;;
     "lab$b" ::= A "mbase" (V "$a") ;;
     "lab$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "lab" !=? V "op") (
      ("$a" ::= V "cd" + 16 ;;
       ASSERT (V "cd$b" <=? V "cd" + 16 &&? V "cd" + 16 + 8 <=? V "cd$e") ;;
       "lab" ::= A "mem" (V "$a") ;;
       "lab$b" ::= A "mbase" (V "$a") ;;
       "lab$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "cd" + 24 ;;
       ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
       "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      CALL "memmove" [V "op" + 0, V "op$b", V "op$e", V "lab" + 0, V "lab$b", V "lab$e", V "l"] ;;
      "$v" ::= V "op" ;;
      "$a" ::= V "cd" + 16 ;;
      ASSERT (V "cd$b" <=? V "cd" + 16 &&? V "cd" + 16 + 8 <=? V "cd$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "op$b" ;;
      "mend"⟦V "$a"⟧ ::= V "op$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
    ("$a" ::= V "cd" + 24 ;;
     ASSERT (V "cd$b" <=? V "cd" + 24 &&? V "cd" + 24 + 8 <=? V "cd$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("op" ::= V "op" + V "l" ;;
     "op$b" ::= V "op$b" ;;
     "op$e" ::= V "op$e") ;;
    "i" ::= V "i" + 1) ;;
  G "ret_squeeze" ::= V "op" - V "st" ;;
  RET

/-- The search-list option of a list of domain names (`search_option` of
the library code). The harness splits the input at commas into at most
8 names (fresh 0-terminated copies, in a NULL-terminated array), stops at
two names equal up to one trailing dot, else encodes them into a fresh
context. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_norm_len" : GVar), ("ret_search_option" : GVar), ("ret_g_alloc" : GVar), ("ret_g_alloc$b" : GVar), ("ret_g_alloc$e" : GVar), ("ret_to_labels" : GVar), ("ret_sort_recs" : GVar), ("ret_sfx_order" : GVar), ("ret_sfx_same" : GVar), ("ret_relink" : GVar), ("ret_shared_tail" : GVar), ("ret_make_refs" : GVar), ("ret_squeeze" : GVar), ("h_kind" : GVar), ("h_r" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar)]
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
    (("main", proc [] [("k" : Var), ("start" : Var), ("pos" : Var), ("sep" : Var), ("c" : Var), ("i" : Var), ("j" : Var), ("la" : Var), ("lb" : Var), ("dup" : Var), ("names" : Var), ("names$b" : Var), ("names$e" : Var), ("nm" : Var), ("nm$b" : Var), ("nm$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("a" : Var), ("a$b" : Var), ("a$e" : Var), ("b" : Var), ("b$b" : Var), ("b$e" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("cf" : Var), ("cf$b" : Var), ("cf$e" : Var), ("$a" : Var), ("$v" : Var)] mainBody) : PName × Proc),
    (("norm_len", proc ["a", "a$b", "a$e"] ["k", "c", "$a", "$v"] norm_lenBody) : PName × Proc),
    (("search_option", proc ["s", "s$b", "s$e", "names", "names$b", "names$e"] [("num" : Var), ("i" : Var), ("nl" : Var), ("need" : Var), ("l" : Var), ("cl" : Var), ("blocks" : Var), ("se" : Var), ("ss" : Var), ("ds" : Var), ("len" : Var), ("rs" : Var), ("rs$b" : Var), ("rs$e" : Var), ("res" : Var), ("res$b" : Var), ("res$e" : Var), ("op" : Var), ("op$b" : Var), ("op$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("nm" : Var), ("nm$b" : Var), ("nm$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("$a" : Var), ("$v" : Var)] search_optionBody) : PName × Proc),
    (("g_alloc", proc ["sz"] ["r", "r$b", "r$e", "$a", "$v"] g_allocBody) : PName × Proc),
    (("to_labels", proc ["cd", "cd$b", "cd$e", "s", "s$b", "s$e"] ["len", "c", "l", "lm", "lm$b", "lm$e", "o", "o$b", "o$e", "$a", "$v"] to_labelsBody) : PName × Proc),
    (("sort_recs", proc ["base", "base$b", "base$e", "n"] ["i", "j", "go", "t", "t$b", "t$e", "x", "x$b", "x$e", "y", "y$b", "y$e", "$a", "$v", "$sp"] sort_recsBody) : PName × Proc),
    (("sfx_order", proc ["a", "a$b", "a$e", "b", "b$b", "b$e"] ["la", "lb", "dk", "ca", "cb", "p", "p$b", "p$e", "$a", "$v"] sfx_orderBody) : PName × Proc),
    (("sfx_same", proc ["a", "a$b", "a$e", "b", "b$b", "b$e"] ["la", "lb", "lm", "i", "x", "y", "go", "da", "da$b", "da$e", "db", "db$b", "db$e", "$a", "$v"] sfx_sameBody) : PName × Proc),
    (("relink", proc ["cd", "cd$b", "cd$e", "n"] ["i", "co", "cur", "cur$b", "cur$e", "nx", "nx$b", "nx$e", "tmp", "tmp$b", "tmp$e", "$a", "$v"] relinkBody) : PName × Proc),
    (("shared_tail", proc ["a", "a$b", "a$e", "b", "b$b", "b$e"] ["dk", "la", "x", "res", "go", "fe", "fe$b", "fe$e", "lab", "lab$b", "lab$e", "st", "st$b", "st$e", "$a", "$v"] shared_tailBody) : PName × Proc),
    (("make_refs", proc ["rs", "rs$b", "rs$e", "last", "last$b", "last$e", "depth"] [("co" : Var), ("nd" : Var), ("go" : Var), ("g2" : Var), ("x" : Var), ("x$b" : Var), ("x$e" : Var), ("y" : Var), ("y$b" : Var), ("y$e" : Var), ("i" : Var), ("i$b" : Var), ("i$e" : Var), ("tg" : Var), ("tg$b" : Var), ("tg$e" : Var), ("gl" : Var), ("gl$b" : Var), ("gl$e" : Var), ("rf" : Var), ("rf$b" : Var), ("rf$e" : Var), ("$a" : Var), ("$v" : Var)] make_refsBody) : PName × Proc),
    (("squeeze", proc ["rs", "rs$b", "rs$e", "n"] [("i" : Var), ("mo" : Var), ("l" : Var), ("co" : Var), ("rl" : Var), ("st" : Var), ("st$b" : Var), ("st$e" : Var), ("op" : Var), ("op$b" : Var), ("op$e" : Var), ("cd" : Var), ("cd$b" : Var), ("cd$e" : Var), ("rd" : Var), ("rd$b" : Var), ("rd$e" : Var), ("lab" : Var), ("lab$b" : Var), ("lab$e" : Var), ("rlab" : Var), ("rlab$b" : Var), ("rlab$e" : Var), ("$a" : Var), ("$v" : Var)] squeezeBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T8180
