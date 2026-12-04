/-
  memsafe benchmark `memsafe_8510`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8510Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND BSD-2-Clause AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8510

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
  (CALL "galloc" [7] ;;
   (G "g_int" ::= G "ret_galloc" + 0 ;;
    G "g_int$b" ::= G "ret_galloc$b" ;;
    G "g_int$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 100 ;;
    "$a" ::= G "g_int" + 0 ;;
    ASSERT (G "g_int$b" <=? G "g_int" + 0 &&? G "g_int" + 0 + 1 <=? G "g_int$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 105 ;;
    "$a" ::= G "g_int" + 1 ;;
    ASSERT (G "g_int$b" <=? G "g_int" + 1 &&? G "g_int" + 1 + 1 <=? G "g_int$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 111 ;;
    "$a" ::= G "g_int" + 2 ;;
    ASSERT (G "g_int$b" <=? G "g_int" + 2 &&? G "g_int" + 2 + 1 <=? G "g_int$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 117 ;;
    "$a" ::= G "g_int" + 3 ;;
    ASSERT (G "g_int$b" <=? G "g_int" + 3 &&? G "g_int" + 3 + 1 <=? G "g_int$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 120 ;;
    "$a" ::= G "g_int" + 4 ;;
    ASSERT (G "g_int$b" <=? G "g_int" + 4 &&? G "g_int" + 4 + 1 <=? G "g_int$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 88 ;;
    "$a" ::= G "g_int" + 5 ;;
    ASSERT (G "g_int$b" <=? G "g_int" + 5 &&? G "g_int" + 5 + 1 <=? G "g_int$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  (CALL "galloc" [4] ;;
   (G "g_lng" ::= G "ret_galloc" + 0 ;;
    G "g_lng$b" ::= G "ret_galloc$b" ;;
    G "g_lng$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 68 ;;
    "$a" ::= G "g_lng" + 0 ;;
    ASSERT (G "g_lng$b" <=? G "g_lng" + 0 &&? G "g_lng" + 0 + 1 <=? G "g_lng$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 79 ;;
    "$a" ::= G "g_lng" + 1 ;;
    ASSERT (G "g_lng$b" <=? G "g_lng" + 1 &&? G "g_lng" + 1 + 1 <=? G "g_lng$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 85 ;;
    "$a" ::= G "g_lng" + 2 ;;
    ASSERT (G "g_lng$b" <=? G "g_lng" + 2 &&? G "g_lng" + 2 + 1 <=? G "g_lng$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  (CALL "galloc" [9] ;;
   (G "g_flt" ::= G "ret_galloc" + 0 ;;
    G "g_flt$b" ::= G "ret_galloc$b" ;;
    G "g_flt$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 97 ;;
    "$a" ::= G "g_flt" + 0 ;;
    ASSERT (G "g_flt$b" <=? G "g_flt" + 0 &&? G "g_flt" + 0 + 1 <=? G "g_flt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 65 ;;
    "$a" ::= G "g_flt" + 1 ;;
    ASSERT (G "g_flt$b" <=? G "g_flt" + 1 &&? G "g_flt" + 1 + 1 <=? G "g_flt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 101 ;;
    "$a" ::= G "g_flt" + 2 ;;
    ASSERT (G "g_flt$b" <=? G "g_flt" + 2 &&? G "g_flt" + 2 + 1 <=? G "g_flt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 69 ;;
    "$a" ::= G "g_flt" + 3 ;;
    ASSERT (G "g_flt$b" <=? G "g_flt" + 3 &&? G "g_flt" + 3 + 1 <=? G "g_flt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 102 ;;
    "$a" ::= G "g_flt" + 4 ;;
    ASSERT (G "g_flt$b" <=? G "g_flt" + 4 &&? G "g_flt" + 4 + 1 <=? G "g_flt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 70 ;;
    "$a" ::= G "g_flt" + 5 ;;
    ASSERT (G "g_flt$b" <=? G "g_flt" + 5 &&? G "g_flt" + 5 + 1 <=? G "g_flt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 103 ;;
    "$a" ::= G "g_flt" + 6 ;;
    ASSERT (G "g_flt$b" <=? G "g_flt" + 6 &&? G "g_flt" + 6 + 1 <=? G "g_flt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 71 ;;
    "$a" ::= G "g_flt" + 7 ;;
    ASSERT (G "g_flt$b" <=? G "g_flt" + 7 &&? G "g_flt" + 7 + 1 <=? G "g_flt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  (CALL "galloc" [7] ;;
   (G "g_flg" ::= G "ret_galloc" + 0 ;;
    G "g_flg$b" ::= G "ret_galloc$b" ;;
    G "g_flg$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 35 ;;
    "$a" ::= G "g_flg" + 0 ;;
    ASSERT (G "g_flg$b" <=? G "g_flg" + 0 &&? G "g_flg" + 0 + 1 <=? G "g_flg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 39 ;;
    "$a" ::= G "g_flg" + 1 ;;
    ASSERT (G "g_flg$b" <=? G "g_flg" + 1 &&? G "g_flg" + 1 + 1 <=? G "g_flg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 48 ;;
    "$a" ::= G "g_flg" + 2 ;;
    ASSERT (G "g_flg$b" <=? G "g_flg" + 2 &&? G "g_flg" + 2 + 1 <=? G "g_flg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 45 ;;
    "$a" ::= G "g_flg" + 3 ;;
    ASSERT (G "g_flg$b" <=? G "g_flg" + 3 &&? G "g_flg" + 3 + 1 <=? G "g_flg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 32 ;;
    "$a" ::= G "g_flg" + 4 ;;
    ASSERT (G "g_flg$b" <=? G "g_flg" + 4 &&? G "g_flg" + 4 + 1 <=? G "g_flg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 43 ;;
    "$a" ::= G "g_flg" + 5 ;;
    ASSERT (G "g_flg$b" <=? G "g_flg" + 5 &&? G "g_flg" + 5 + 1 <=? G "g_flg$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "l" ::= V "x" % 64 ;;
    WHEN (G "$n" - 1 <? V "l") ("l" ::= G "$n" - 1) ;;
    IF (V "x" ==? 255) (
      G "h_c" ::= 0 ;;
      G "h_c$b" ::= 0 ;;
      G "h_c$e" ::= 0) (
      CALL "make_text" [G "$in" + 1, G "$in$b", G "$in$e", V "l"] ;;
      G "h_c" ::= G "ret_make_text" + 0 ;;
      G "h_c$b" ::= G "ret_make_text$b" ;;
      G "h_c$e" ::= G "ret_make_text$e") ;;
    CALL "make_text" [G "$in" + (1 + V "l"), G "$in$b", G "$in$e", G "$n" - 1 - V "l"] ;;
    (G "h_s" ::= G "ret_make_text" + 0 ;;
     G "h_s$b" ::= G "ret_make_text$b" ;;
     G "h_s$e" ::= G "ret_make_text$e") ;;
    IF (V "x" !=? 255 &&? G "h_c" ==? 0 ||? G "h_s" ==? 0) (
      G "h_nomem" ::= 1) (
      CALL "spec_check" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_s" + 0, G "h_s$b", G "h_s$e"] ;;
      IF (G "ret_spec_check" ==? 0) (
        G "h_r" ::= 0) (
        IF (G "ret_spec_check" ==? G "h_c") (G "h_r" ::= 1) (G "h_r" ::= 2))))

def spec_checkBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (WHEN (V "f1" ==? 0) (
     (G "ret_spec_check" ::= V "f2" + 0 ;;
      G "ret_spec_check$b" ::= V "f2$b" ;;
      G "ret_spec_check$e" ::= V "f2$e") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "alloca" [8] ;;
   ("p1" ::= G "ret_alloca" + 0 ;;
    "p1$b" ::= G "ret_alloca$b" ;;
    "p1$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [8] ;;
   ("p2" ::= G "ret_alloca" + 0 ;;
    "p2$b" ::= G "ret_alloca$b" ;;
    "p2$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "f1" ;;
    "$a" ::= V "p1" + 0 ;;
    ASSERT (V "p1$b" <=? V "p1" + 0 &&? V "p1" + 0 + 8 <=? V "p1$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "f1$b" ;;
    "mend"⟦V "$a"⟧ ::= V "f1$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   "t1" ::= 0 ;;
   ("$v" ::= V "f2" ;;
    "$a" ::= V "p2" + 0 ;;
    ASSERT (V "p2$b" <=? V "p2" + 0 &&? V "p2" + 0 + 8 <=? V "p2$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "f2$b" ;;
    "mend"⟦V "$a"⟧ ::= V "f2$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   "t2" ::= 0 ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     CALL "next_spec" [V "p1" + 0, V "p1$b", V "p1$e", V "t1"] ;;
     "t1" ::= G "ret_next_spec" ;;
     IF (V "t1" ==? 24) (
       "go" ::= 0) (
       WHEN (V "t1" ==? 25) (
         (G "ret_spec_check" ::= V "f2" + 0 ;;
          G "ret_spec_check$b" ::= V "f2$b" ;;
          G "ret_spec_check$e" ::= V "f2$e") ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       CALL "next_spec" [V "p2" + 0, V "p2$b", V "p2$e", V "t2"] ;;
       "t2" ::= G "ret_next_spec" ;;
       WHEN (V "t1" !=? V "t2") (
         (G "ret_spec_check" ::= V "f2" + 0 ;;
          G "ret_spec_check$b" ::= V "f2$b" ;;
          G "ret_spec_check$e" ::= V "f2$e") ;;
         G "stk_top" ::= V "$sp" ;;
         RET))) ;;
   (G "ret_spec_check" ::= V "f1" + 0 ;;
    G "ret_spec_check$b" ::= V "f1$b" ;;
    G "ret_spec_check$e" ::= V "f1$e") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def next_specBody : Cmd :=
  WHEN (V "prev" ==? 22) (
    ("$a" ::= V "pf" + 0 ;;
     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    ("q" ::= V "q" + 1 ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    ("$v" ::= V "q" ;;
     "$a" ::= V "pf" + 0 ;;
     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "q$b" ;;
     "mend"⟦V "$a"⟧ ::= V "q$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    CALL "next_spec_width" [V "pf" + 0, V "pf$b", V "pf$e"] ;;
    G "ret_next_spec" ::= G "ret_next_spec_width" ;;
    RET) ;;
  WHEN (V "prev" ==? 23) (
    ("$a" ::= V "pf" + 0 ;;
     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    ("q" ::= V "q" + 1 ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    ("$v" ::= V "q" ;;
     "$a" ::= V "pf" + 0 ;;
     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "q$b" ;;
     "mend"⟦V "$a"⟧ ::= V "q$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    CALL "next_spec_len" [V "pf" + 0, V "pf$b", V "pf$e"] ;;
    G "ret_next_spec" ::= G "ret_next_spec_len" ;;
    RET) ;;
  ("$a" ::= V "pf" + 0 ;;
   ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
   "f" ::= A "mem" (V "$a") ;;
   "f$b" ::= A "mbase" (V "$a") ;;
   "f$e" ::= A "mend" (V "$a")) ;;
  "inf" ::= 0 ;;
  WHILE (V "inf" ==? 0) (
    CALL "seek_char" [V "f" + 0, V "f$b", V "f$e", 37] ;;
    ("f" ::= G "ret_seek_char" + 0 ;;
     "f$b" ::= G "ret_seek_char$b" ;;
     "f$e" ::= G "ret_seek_char$e") ;;
    WHEN (V "f" ==? 0) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec" ::= 24 ;;
      RET) ;;
    ("f" ::= V "f" + 1 ;;
     "f$b" ::= V "f$b" ;;
     "f$e" ::= V "f$e") ;;
    ("$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "y" ==? 0) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec" ::= 25 ;;
      RET) ;;
    ("$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "y" !=? 37) (
      "inf" ::= 1) (
      "f" ::= V "f" + 1 ;;
      "f$b" ::= V "f$b" ;;
      "f$e" ::= V "f$e")) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "y" ==? 0) (
      "go" ::= 0) (
      (("$a" ::= V "f" + 0 ;;
        ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * 0) ;;
       CALL "seek_char" [G "g_flg" + 0, G "g_flg$b", G "g_flg$e", V "y"] ;;
       IF (G "ret_seek_char" !=? 0) ("x" ::= 1) ("x" ::= 0)) ;;
      IF (V "x" ==? 1) (
        "f" ::= V "f" + 1 ;;
        "f$b" ::= V "f$b" ;;
        "f$e" ::= V "f$e") (
        "go" ::= 0))) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 42) (
    ("$v" ::= V "f" ;;
     "$a" ::= V "pf" + 0 ;;
     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
     "mend"⟦V "$a"⟧ ::= V "f$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_next_spec" ::= 22 ;;
    RET) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  CALL "digit_char" [V "y"] ;;
  WHILE (G "ret_digit_char" !=? 0) (
    ("f" ::= V "f" + 1 ;;
     "f$b" ::= V "f$b" ;;
     "f$e" ::= V "f$e") ;;
    ("$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "digit_char" [V "y"]) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 0) (
    ("$v" ::= V "f" ;;
     "$a" ::= V "pf" + 0 ;;
     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
     "mend"⟦V "$a"⟧ ::= V "f$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_next_spec" ::= 25 ;;
    RET) ;;
  ("$v" ::= V "f" ;;
   "$a" ::= V "pf" + 0 ;;
   ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
   "mend"⟦V "$a"⟧ ::= V "f$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  CALL "next_spec_width" [V "pf" + 0, V "pf$b", V "pf$e"] ;;
  G "ret_next_spec" ::= G "ret_next_spec_width" ;;
  RET

def next_spec_widthBody : Cmd :=
  ("$a" ::= V "pf" + 0 ;;
   ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
   "f" ::= A "mem" (V "$a") ;;
   "f$b" ::= A "mbase" (V "$a") ;;
   "f$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 46) (
    ("f" ::= V "f" + 1 ;;
     "f$b" ::= V "f$b" ;;
     "f$e" ::= V "f$e") ;;
    ("$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "y" ==? 42) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_width" ::= 23 ;;
      RET) ;;
    ("$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "digit_char" [V "y"] ;;
    WHILE (G "ret_digit_char" !=? 0) (
      ("f" ::= V "f" + 1 ;;
       "f$b" ::= V "f$b" ;;
       "f$e" ::= V "f$e") ;;
      ("$a" ::= V "f" + 0 ;;
       ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * 0) ;;
      CALL "digit_char" [V "y"]) ;;
    ("$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "y" ==? 0) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_width" ::= 25 ;;
      RET)) ;;
  ("$v" ::= V "f" ;;
   "$a" ::= V "pf" + 0 ;;
   ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
   "mend"⟦V "$a"⟧ ::= V "f$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  CALL "next_spec_len" [V "pf" + 0, V "pf$b", V "pf$e"] ;;
  G "ret_next_spec_width" ::= G "ret_next_spec_len" ;;
  RET

def next_spec_lenBody : Cmd :=
  ("$a" ::= V "pf" + 0 ;;
   ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
   "f" ::= A "mem" (V "$a") ;;
   "f$b" ::= A "mbase" (V "$a") ;;
   "f$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "y" ==? 104) (
    ("f" ::= V "f" + 1 ;;
     "f$b" ::= V "f$b" ;;
     "f$e" ::= V "f$e") ;;
    ("$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "y" ==? 0) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 25 ;;
      RET) ;;
    ("$a" ::= V "f" + 0 ;;
     ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "y" ==? 104) (
      ("f" ::= V "f" + 1 ;;
       "f$b" ::= V "f$b" ;;
       "f$e" ::= V "f$e") ;;
      "md" ::= 1) (
      "md" ::= 2)) (
    IF (V "y" ==? 106) (
      ("f" ::= V "f" + 1 ;;
       "f$b" ::= V "f$b" ;;
       "f$e" ::= V "f$e") ;;
      "md" ::= 5) (
      IF (V "y" ==? 108) (
        ("f" ::= V "f" + 1 ;;
         "f$b" ::= V "f$b" ;;
         "f$e" ::= V "f$e") ;;
        ("$a" ::= V "f" + 0 ;;
         ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "y" ==? 0) (
          ("$v" ::= V "f" ;;
           "$a" ::= V "pf" + 0 ;;
           ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
           "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
           "mend"⟦V "$a"⟧ ::= V "f$e" ;;
           "mem"⟦V "$a"⟧ ::= V "$v" ;;
           "mem"⟦V "$a" + 1⟧ ::= 0 ;;
           "mem"⟦V "$a" + 2⟧ ::= 0 ;;
           "mem"⟦V "$a" + 3⟧ ::= 0 ;;
           "mem"⟦V "$a" + 4⟧ ::= 0 ;;
           "mem"⟦V "$a" + 5⟧ ::= 0 ;;
           "mem"⟦V "$a" + 6⟧ ::= 0 ;;
           "mem"⟦V "$a" + 7⟧ ::= 0 ;;
           SKIP) ;;
          G "ret_next_spec_len" ::= 25 ;;
          RET) ;;
        ("$a" ::= V "f" + 0 ;;
         ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "y" ==? 108) (
          ("f" ::= V "f" + 1 ;;
           "f$b" ::= V "f$b" ;;
           "f$e" ::= V "f$e") ;;
          "md" ::= 4) (
          "md" ::= 3)) (
        IF (V "y" ==? 113) (
          ("f" ::= V "f" + 1 ;;
           "f$b" ::= V "f$b" ;;
           "f$e" ::= V "f$e") ;;
          "md" ::= 4) (
          IF (V "y" ==? 116) (
            ("f" ::= V "f" + 1 ;;
             "f$b" ::= V "f$b" ;;
             "f$e" ::= V "f$e") ;;
            "md" ::= 7) (
            IF (V "y" ==? 122) (
              ("f" ::= V "f" + 1 ;;
               "f$b" ::= V "f$b" ;;
               "f$e" ::= V "f$e") ;;
              "md" ::= 8) (
              IF (V "y" ==? 76) (
                ("f" ::= V "f" + 1 ;;
                 "f$b" ::= V "f$b" ;;
                 "f$e" ::= V "f$e") ;;
                "md" ::= 6) (
                "md" ::= 0))))))) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 0) (
    ("$v" ::= V "f" ;;
     "$a" ::= V "pf" + 0 ;;
     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
     "mend"⟦V "$a"⟧ ::= V "f$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_next_spec_len" ::= 25 ;;
    RET) ;;
  (("$a" ::= V "f" + 0 ;;
    ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * 0) ;;
   CALL "seek_char" [G "g_int" + 0, G "g_int$b", G "g_int$e", V "y"] ;;
   IF (G "ret_seek_char" !=? 0) ("x" ::= 1) ("x" ::= 0)) ;;
  WHEN (V "x" ==? 1) (
    IF (V "md" ==? 3) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 4 ;;
      RET) (
      IF (V "md" ==? 4) (
        ("$v" ::= V "f" ;;
         "$a" ::= V "pf" + 0 ;;
         ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
         "mend"⟦V "$a"⟧ ::= V "f$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        G "ret_next_spec_len" ::= 5 ;;
        RET) (
        IF (V "md" ==? 5) (
          ("$v" ::= V "f" ;;
           "$a" ::= V "pf" + 0 ;;
           ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
           "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
           "mend"⟦V "$a"⟧ ::= V "f$e" ;;
           "mem"⟦V "$a"⟧ ::= V "$v" ;;
           "mem"⟦V "$a" + 1⟧ ::= 0 ;;
           "mem"⟦V "$a" + 2⟧ ::= 0 ;;
           "mem"⟦V "$a" + 3⟧ ::= 0 ;;
           "mem"⟦V "$a" + 4⟧ ::= 0 ;;
           "mem"⟦V "$a" + 5⟧ ::= 0 ;;
           "mem"⟦V "$a" + 6⟧ ::= 0 ;;
           "mem"⟦V "$a" + 7⟧ ::= 0 ;;
           SKIP) ;;
          G "ret_next_spec_len" ::= 6 ;;
          RET) (
          IF (V "md" ==? 7) (
            ("$v" ::= V "f" ;;
             "$a" ::= V "pf" + 0 ;;
             ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
             "mend"⟦V "$a"⟧ ::= V "f$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
            G "ret_next_spec_len" ::= 7 ;;
            RET) (
            IF (V "md" ==? 8) (
              ("$v" ::= V "f" ;;
               "$a" ::= V "pf" + 0 ;;
               ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
               "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
               "mend"⟦V "$a"⟧ ::= V "f$e" ;;
               "mem"⟦V "$a"⟧ ::= V "$v" ;;
               "mem"⟦V "$a" + 1⟧ ::= 0 ;;
               "mem"⟦V "$a" + 2⟧ ::= 0 ;;
               "mem"⟦V "$a" + 3⟧ ::= 0 ;;
               "mem"⟦V "$a" + 4⟧ ::= 0 ;;
               "mem"⟦V "$a" + 5⟧ ::= 0 ;;
               "mem"⟦V "$a" + 6⟧ ::= 0 ;;
               "mem"⟦V "$a" + 7⟧ ::= 0 ;;
               SKIP) ;;
              G "ret_next_spec_len" ::= 8 ;;
              RET) (
              IF (V "md" ==? 1) (
                ("$v" ::= V "f" ;;
                 "$a" ::= V "pf" + 0 ;;
                 ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
                 "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
                 "mend"⟦V "$a"⟧ ::= V "f$e" ;;
                 "mem"⟦V "$a"⟧ ::= V "$v" ;;
                 "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                 SKIP) ;;
                G "ret_next_spec_len" ::= 2 ;;
                RET) (
                IF (V "md" ==? 2) (
                  ("$v" ::= V "f" ;;
                   "$a" ::= V "pf" + 0 ;;
                   ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
                   "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
                   "mend"⟦V "$a"⟧ ::= V "f$e" ;;
                   "mem"⟦V "$a"⟧ ::= V "$v" ;;
                   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                   SKIP) ;;
                  G "ret_next_spec_len" ::= 2 ;;
                  RET) (
                  IF (V "md" ==? 0) (
                    ("$v" ::= V "f" ;;
                     "$a" ::= V "pf" + 0 ;;
                     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
                     "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
                     "mend"⟦V "$a"⟧ ::= V "f$e" ;;
                     "mem"⟦V "$a"⟧ ::= V "$v" ;;
                     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                     SKIP) ;;
                    G "ret_next_spec_len" ::= 2 ;;
                    RET) (
                    ("$v" ::= V "f" ;;
                     "$a" ::= V "pf" + 0 ;;
                     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
                     "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
                     "mend"⟦V "$a"⟧ ::= V "f$e" ;;
                     "mem"⟦V "$a"⟧ ::= V "$v" ;;
                     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                     SKIP) ;;
                    G "ret_next_spec_len" ::= 25 ;;
                    RET))))))))) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 110) (
    IF (V "md" ==? 1) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 10 ;;
      RET) (
      IF (V "md" ==? 2) (
        ("$v" ::= V "f" ;;
         "$a" ::= V "pf" + 0 ;;
         ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
         "mend"⟦V "$a"⟧ ::= V "f$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        G "ret_next_spec_len" ::= 11 ;;
        RET) (
        IF (V "md" ==? 3) (
          ("$v" ::= V "f" ;;
           "$a" ::= V "pf" + 0 ;;
           ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
           "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
           "mend"⟦V "$a"⟧ ::= V "f$e" ;;
           "mem"⟦V "$a"⟧ ::= V "$v" ;;
           "mem"⟦V "$a" + 1⟧ ::= 0 ;;
           "mem"⟦V "$a" + 2⟧ ::= 0 ;;
           "mem"⟦V "$a" + 3⟧ ::= 0 ;;
           "mem"⟦V "$a" + 4⟧ ::= 0 ;;
           "mem"⟦V "$a" + 5⟧ ::= 0 ;;
           "mem"⟦V "$a" + 6⟧ ::= 0 ;;
           "mem"⟦V "$a" + 7⟧ ::= 0 ;;
           SKIP) ;;
          G "ret_next_spec_len" ::= 13 ;;
          RET) (
          IF (V "md" ==? 4) (
            ("$v" ::= V "f" ;;
             "$a" ::= V "pf" + 0 ;;
             ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
             "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
             "mend"⟦V "$a"⟧ ::= V "f$e" ;;
             "mem"⟦V "$a"⟧ ::= V "$v" ;;
             "mem"⟦V "$a" + 1⟧ ::= 0 ;;
             "mem"⟦V "$a" + 2⟧ ::= 0 ;;
             "mem"⟦V "$a" + 3⟧ ::= 0 ;;
             "mem"⟦V "$a" + 4⟧ ::= 0 ;;
             "mem"⟦V "$a" + 5⟧ ::= 0 ;;
             "mem"⟦V "$a" + 6⟧ ::= 0 ;;
             "mem"⟦V "$a" + 7⟧ ::= 0 ;;
             SKIP) ;;
            G "ret_next_spec_len" ::= 14 ;;
            RET) (
            IF (V "md" ==? 5) (
              ("$v" ::= V "f" ;;
               "$a" ::= V "pf" + 0 ;;
               ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
               "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
               "mend"⟦V "$a"⟧ ::= V "f$e" ;;
               "mem"⟦V "$a"⟧ ::= V "$v" ;;
               "mem"⟦V "$a" + 1⟧ ::= 0 ;;
               "mem"⟦V "$a" + 2⟧ ::= 0 ;;
               "mem"⟦V "$a" + 3⟧ ::= 0 ;;
               "mem"⟦V "$a" + 4⟧ ::= 0 ;;
               "mem"⟦V "$a" + 5⟧ ::= 0 ;;
               "mem"⟦V "$a" + 6⟧ ::= 0 ;;
               "mem"⟦V "$a" + 7⟧ ::= 0 ;;
               SKIP) ;;
              G "ret_next_spec_len" ::= 15 ;;
              RET) (
              IF (V "md" ==? 7) (
                ("$v" ::= V "f" ;;
                 "$a" ::= V "pf" + 0 ;;
                 ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
                 "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
                 "mend"⟦V "$a"⟧ ::= V "f$e" ;;
                 "mem"⟦V "$a"⟧ ::= V "$v" ;;
                 "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                 "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                 SKIP) ;;
                G "ret_next_spec_len" ::= 16 ;;
                RET) (
                IF (V "md" ==? 8) (
                  ("$v" ::= V "f" ;;
                   "$a" ::= V "pf" + 0 ;;
                   ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
                   "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
                   "mend"⟦V "$a"⟧ ::= V "f$e" ;;
                   "mem"⟦V "$a"⟧ ::= V "$v" ;;
                   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                   SKIP) ;;
                  G "ret_next_spec_len" ::= 17 ;;
                  RET) (
                  IF (V "md" ==? 0) (
                    ("$v" ::= V "f" ;;
                     "$a" ::= V "pf" + 0 ;;
                     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
                     "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
                     "mend"⟦V "$a"⟧ ::= V "f$e" ;;
                     "mem"⟦V "$a"⟧ ::= V "$v" ;;
                     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                     SKIP) ;;
                    G "ret_next_spec_len" ::= 12 ;;
                    RET) (
                    ("$v" ::= V "f" ;;
                     "$a" ::= V "pf" + 0 ;;
                     ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
                     "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
                     "mend"⟦V "$a"⟧ ::= V "f$e" ;;
                     "mem"⟦V "$a"⟧ ::= V "$v" ;;
                     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                     SKIP) ;;
                    G "ret_next_spec_len" ::= 25 ;;
                    RET))))))))) ;;
  (("$a" ::= V "f" + 0 ;;
    ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * 0) ;;
   CALL "seek_char" [G "g_lng" + 0, G "g_lng$b", G "g_lng$e", V "y"] ;;
   IF (G "ret_seek_char" !=? 0) ("x" ::= 1) ("x" ::= 0)) ;;
  WHEN (V "x" ==? 1) (
    IF (V "md" !=? 0) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 25 ;;
      RET) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 4 ;;
      RET)) ;;
  (("$a" ::= V "f" + 0 ;;
    ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * 0) ;;
   CALL "seek_char" [G "g_flt" + 0, G "g_flt$b", G "g_flt$e", V "y"] ;;
   IF (G "ret_seek_char" !=? 0) ("x" ::= 1) ("x" ::= 0)) ;;
  WHEN (V "x" ==? 1) (
    IF (V "md" ==? 6) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 19 ;;
      RET) (
      IF (V "md" ==? 3) (
        ("$v" ::= V "f" ;;
         "$a" ::= V "pf" + 0 ;;
         ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
         "mend"⟦V "$a"⟧ ::= V "f$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        G "ret_next_spec_len" ::= 18 ;;
        RET) (
        IF (V "md" ==? 0) (
          ("$v" ::= V "f" ;;
           "$a" ::= V "pf" + 0 ;;
           ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
           "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
           "mend"⟦V "$a"⟧ ::= V "f$e" ;;
           "mem"⟦V "$a"⟧ ::= V "$v" ;;
           "mem"⟦V "$a" + 1⟧ ::= 0 ;;
           "mem"⟦V "$a" + 2⟧ ::= 0 ;;
           "mem"⟦V "$a" + 3⟧ ::= 0 ;;
           "mem"⟦V "$a" + 4⟧ ::= 0 ;;
           "mem"⟦V "$a" + 5⟧ ::= 0 ;;
           "mem"⟦V "$a" + 6⟧ ::= 0 ;;
           "mem"⟦V "$a" + 7⟧ ::= 0 ;;
           SKIP) ;;
          G "ret_next_spec_len" ::= 18 ;;
          RET) (
          ("$v" ::= V "f" ;;
           "$a" ::= V "pf" + 0 ;;
           ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
           "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
           "mend"⟦V "$a"⟧ ::= V "f$e" ;;
           "mem"⟦V "$a"⟧ ::= V "$v" ;;
           "mem"⟦V "$a" + 1⟧ ::= 0 ;;
           "mem"⟦V "$a" + 2⟧ ::= 0 ;;
           "mem"⟦V "$a" + 3⟧ ::= 0 ;;
           "mem"⟦V "$a" + 4⟧ ::= 0 ;;
           "mem"⟦V "$a" + 5⟧ ::= 0 ;;
           "mem"⟦V "$a" + 6⟧ ::= 0 ;;
           "mem"⟦V "$a" + 7⟧ ::= 0 ;;
           SKIP) ;;
          G "ret_next_spec_len" ::= 25 ;;
          RET)))) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 99) (
    IF (V "md" ==? 3) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 3 ;;
      RET) (
      IF (V "md" ==? 0) (
        ("$v" ::= V "f" ;;
         "$a" ::= V "pf" + 0 ;;
         ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
         "mend"⟦V "$a"⟧ ::= V "f$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        G "ret_next_spec_len" ::= 2 ;;
        RET) (
        ("$v" ::= V "f" ;;
         "$a" ::= V "pf" + 0 ;;
         ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
         "mend"⟦V "$a"⟧ ::= V "f$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        G "ret_next_spec_len" ::= 25 ;;
        RET))) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 67) (
    IF (V "md" !=? 0) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 25 ;;
      RET) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 3 ;;
      RET)) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 115) (
    IF (V "md" ==? 3) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 21 ;;
      RET) (
      IF (V "md" ==? 0) (
        ("$v" ::= V "f" ;;
         "$a" ::= V "pf" + 0 ;;
         ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
         "mend"⟦V "$a"⟧ ::= V "f$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        G "ret_next_spec_len" ::= 20 ;;
        RET) (
        ("$v" ::= V "f" ;;
         "$a" ::= V "pf" + 0 ;;
         ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
         "mend"⟦V "$a"⟧ ::= V "f$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        G "ret_next_spec_len" ::= 25 ;;
        RET))) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 83) (
    IF (V "md" !=? 0) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 25 ;;
      RET) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 21 ;;
      RET)) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "y" ==? 112) (
    IF (V "md" !=? 0) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 25 ;;
      RET) (
      ("$v" ::= V "f" ;;
       "$a" ::= V "pf" + 0 ;;
       ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
       "mend"⟦V "$a"⟧ ::= V "f$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      G "ret_next_spec_len" ::= 9 ;;
      RET)) ;;
  ("$v" ::= V "f" ;;
   "$a" ::= V "pf" + 0 ;;
   ASSERT (V "pf$b" <=? V "pf" + 0 &&? V "pf" + 0 + 8 <=? V "pf$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
   "mend"⟦V "$a"⟧ ::= V "f$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  G "ret_next_spec_len" ::= 25 ;;
  RET

def digit_charBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57) (
    G "ret_digit_char" ::= 1 ;;
    RET) (
    G "ret_digit_char" ::= 0 ;;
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

/-- Checking that a format string's conversions match those of a reference
format (`spec_check`, `next_spec`, `next_spec_width`, `next_spec_len`). The
harness: a length `in[0] % 64` (at most the input left); the first format a
0-terminated copy of that many input bytes (NULL when `in[0]` is 255), the
reference format a copy of the rest; then one call, keeping which format came
back. The four character sets the scanner looks characters up in are zeroed
global objects filled with their characters. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_spec_check" : GVar), ("ret_spec_check$b" : GVar), ("ret_spec_check$e" : GVar), ("ret_next_spec" : GVar), ("ret_next_spec_width" : GVar), ("ret_next_spec_len" : GVar), ("g_int" : GVar), ("g_int$b" : GVar), ("g_int$e" : GVar), ("g_lng" : GVar), ("g_lng$b" : GVar), ("g_lng$e" : GVar), ("g_flt" : GVar), ("g_flt$b" : GVar), ("g_flt$e" : GVar), ("g_flg" : GVar), ("g_flg$b" : GVar), ("g_flg$e" : GVar), ("ret_digit_char" : GVar), ("ret_hex_char" : GVar), ("ret_upper_char" : GVar), ("ret_graph_char" : GVar), ("ret_ascii_char" : GVar), ("ret_lower_of" : GVar), ("ret_text_order" : GVar), ("ret_text_order_n" : GVar), ("last_err" : GVar), ("ret_seek_char" : GVar), ("ret_seek_char$b" : GVar), ("ret_seek_char$e" : GVar), ("ret_grow_array" : GVar), ("ret_grow_array$b" : GVar), ("ret_grow_array$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("ret_star_buf" : GVar), ("ret_star_buf$b" : GVar), ("ret_star_buf$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("h_k" : GVar), ("h_a" : GVar), ("h_x" : GVar)]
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
    (("main", proc [] ["x", "l", "$a", "$v"] mainBody) : PName × Proc),
    (("spec_check", proc ["f1", "f1$b", "f1$e", "f2", "f2$b", "f2$e"] ["p1", "p1$b", "p1$e", "p2", "p2$b", "p2$e", "t1", "t2", "go", "$a", "$v", "$sp"] spec_checkBody) : PName × Proc),
    (("next_spec", proc ["pf", "pf$b", "pf$e", "prev"] ["f", "f$b", "f$e", "q", "q$b", "q$e", "inf", "x", "y", "go", "$a", "$v"] next_specBody) : PName × Proc),
    (("next_spec_width", proc ["pf", "pf$b", "pf$e"] ["f", "f$b", "f$e", "y", "$a", "$v"] next_spec_widthBody) : PName × Proc),
    (("next_spec_len", proc ["pf", "pf$b", "pf$e"] ["f", "f$b", "f$e", "md", "x", "y", "$a", "$v"] next_spec_lenBody) : PName × Proc),
    (("digit_char", proc ["c"] ["$a", "$v"] digit_charBody) : PName × Proc),
    (("seek_char", proc ["s", "s$b", "s$e", "c"] ["x", "$a", "$v"] seek_charBody) : PName × Proc),
    (("make_text", proc ["p", "p$b", "p$e", "k"] ["t", "t$b", "t$e", "$a", "$v"] make_textBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T8510
