/-
  memsafe benchmark `memsafe_8225`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T8225Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND BSD-2-Clause AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T8225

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
  CALL "list_make" [] ;;
  (G "h_c" ::= G "ret_list_make" + 0 ;;
   G "h_c$b" ::= G "ret_list_make$b" ;;
   G "h_c$e" ::= G "ret_list_make$e") ;;
  IF (G "h_c" ==? 0) (
    G "h_nomem" ::= 1) (
    G "h_a" ::= 0 ;;
    G "h_k" ::= 0 ;;
    G "h_x" ::= 0 ;;
    "i" ::= 0 ;;
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1 &&? V "i" <? G "$n") (
      ("$a" ::= G "$in" + V "i" ;;
       ASSERT (G "$in$b" <=? G "$in" + V "i" &&? G "$in" + V "i" + 1 <=? G "$in$e") ;;
       "o" ::= A "mem" (V "$a") + 256 * 0) ;;
      "i" ::= V "i" + 1 ;;
      "l" ::= V "o" / 4 % 16 ;;
      WHEN (G "$n" - V "i" <? V "l") ("l" ::= G "$n" - V "i") ;;
      CALL "make_text" [G "$in" + V "i", G "$in$b", G "$in$e", V "l"] ;;
      ("tok" ::= G "ret_make_text" + 0 ;;
       "tok$b" ::= G "ret_make_text$b" ;;
       "tok$e" ::= G "ret_make_text$e") ;;
      IF (V "tok" ==? 0) (
        G "h_nomem" ::= 1 ;;
        "go" ::= 0) (
        "i" ::= V "i" + V "l" ;;
        IF (V "o" % 4 <? 2) (
          CALL "list_add" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "tok" + 0, V "tok$b", V "tok$e"] ;;
          WHEN (G "ret_list_add" ==? 0) (G "h_a" ::= G "h_a" + 1)) (
          IF (V "o" % 4 ==? 2) (
            CALL "list_lookup" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "tok" + 0, V "tok$b", V "tok$e"] ;;
            WHEN (G "ret_list_lookup" !=? 0) (G "h_k" ::= G "h_k" + 1)) (
            CALL "list_drop" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "tok" + 0, V "tok$b", V "tok$e", 1] ;;
            WHEN (G "ret_list_drop" ==? 0) (G "h_x" ::= G "h_x" + 1))))) ;;
    WHEN (G "h_nomem" ==? 0) (
      ("$a" ::= G "h_c" + 16 ;;
       ASSERT (G "h_c$b" <=? G "h_c" + 16 &&? G "h_c" + 16 + 8 <=? G "h_c$e") ;;
       G "h_r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$a" ::= G "h_c" + 8 ;;
       ASSERT (G "h_c$b" <=? G "h_c" + 8 &&? G "h_c" + 8 + 8 <=? G "h_c$e") ;;
       G "h_r2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$a" ::= G "h_c" + 0 ;;
       ASSERT (G "h_c$b" <=? G "h_c" + 0 &&? G "h_c" + 0 + 8 <=? G "h_c$e") ;;
       G "h_b" ::= A "mem" (V "$a") ;;
       G "h_b$b" ::= A "mbase" (V "$a") ;;
       G "h_b$e" ::= A "mend" (V "$a")) ;;
      CALL "list_release" [G "h_c" + 0, G "h_c$b", G "h_c$e", 1]))

def list_makeBody : Cmd :=
  CALL "malloc" [24] ;;
  ("l" ::= G "ret_malloc" + 0 ;;
   "l$b" ::= G "ret_malloc$b" ;;
   "l$e" ::= G "ret_malloc$e") ;;
  WHEN (V "l" ==? 0) (
    (G "ret_list_make" ::= 0 ;;
     G "ret_list_make$b" ::= 0 ;;
     G "ret_list_make$e" ::= 0) ;;
    RET) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "l" + 16 ;;
   ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 20 ;;
   "$a" ::= V "l" + 8 ;;
   ASSERT (V "l$b" <=? V "l" + 8 &&? V "l" + 8 + 8 <=? V "l$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("a" ::= 0 ;;
   "a$b" ::= 0 ;;
   "a$e" ::= 0) ;;
  ("$a" ::= V "l" + 8 ;;
   ASSERT (V "l$b" <=? V "l" + 8 &&? V "l" + 8 + 8 <=? V "l$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "grow_array" [V "a" + 0, V "a$b", V "a$e", V "x", 8] ;;
  ("a" ::= G "ret_grow_array" + 0 ;;
   "a$b" ::= G "ret_grow_array$b" ;;
   "a$e" ::= G "ret_grow_array$e") ;;
  ("$v" ::= V "a" ;;
   "$a" ::= V "l" + 0 ;;
   ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "a$b" ;;
   "mend"⟦V "$a"⟧ ::= V "a$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "l" + 0 ;;
   ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "a" ==? 0) (
    CALL "free" [V "l" + 0, V "l$b", V "l$e"] ;;
    "l" ::= 0 ;;
    "l$b" ::= 0 ;;
    "l$e" ::= 0) ;;
  (G "ret_list_make" ::= V "l" + 0 ;;
   G "ret_list_make$b" ::= V "l$b" ;;
   G "ret_list_make$e" ::= V "l$e") ;;
  RET

def list_addBody : Cmd :=
  ("$a" ::= V "l" + 16 ;;
   ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "l" + 8 ;;
   ASSERT (V "l$b" <=? V "l" + 8 &&? V "l" + 8 + 8 <=? V "l$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "x" ==? BV.sub 64 (V "y") 1) (
    ("$a" ::= V "l" + 0 ;;
     ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
     "a" ::= A "mem" (V "$a") ;;
     "a$b" ::= A "mbase" (V "$a") ;;
     "a$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "l" + 8 ;;
     ASSERT (V "l$b" <=? V "l" + 8 &&? V "l" + 8 + 8 <=? V "l$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "grow_array" [V "a" + 0, V "a$b", V "a$e", BV.add 64 (V "y") 20, 8] ;;
    ("nw" ::= G "ret_grow_array" + 0 ;;
     "nw$b" ::= G "ret_grow_array$b" ;;
     "nw$e" ::= G "ret_grow_array$e") ;;
    WHEN (V "nw" ==? 0) (
      G "ret_list_add" ::= -1 ;;
      RET) ;;
    ("$a" ::= V "l" + 8 ;;
     ASSERT (V "l$b" <=? V "l" + 8 &&? V "l" + 8 + 8 <=? V "l$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= BV.add 64 (V "y") 20 ;;
     "$a" ::= V "l" + 8 ;;
     ASSERT (V "l$b" <=? V "l" + 8 &&? V "l" + 8 + 8 <=? V "l$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "$v" ::= V "nw" ;;
    "$a" ::= V "l" + 0 ;;
    ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "nw$b" ;;
    "mend"⟦V "$a"⟧ ::= V "nw$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
  ("$a" ::= V "l" + 0 ;;
   ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "l" + 16 ;;
   ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "x") 1 ;;
   "$a" ::= V "l" + 16 ;;
   ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "s" ;;
   "$a" ::= V "a" + 8 * V "x" ;;
   ASSERT (V "a$b" <=? V "a" + 8 * V "x" &&? V "a" + 8 * V "x" + 8 <=? V "a$e") ;;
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
   SKIP) ;;
  G "ret_list_add" ::= 0 ;;
  RET

def list_releaseBody : Cmd :=
  WHEN (V "l" ==? 0) RET ;;
  ("$a" ::= V "l" + 0 ;;
   ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "a" !=? 0) (
    WHEN (V "all" !=? 0) (
      "i" ::= 0 ;;
      ("$a" ::= V "l" + 16 ;;
       ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      WHILE (V "i" <? V "x") (
        ("$a" ::= V "l" + 0 ;;
         ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
         "a" ::= A "mem" (V "$a") ;;
         "a$b" ::= A "mbase" (V "$a") ;;
         "a$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "a" + 8 * V "i" ;;
         ASSERT (V "a$b" <=? V "a" + 8 * V "i" &&? V "a" + 8 * V "i" + 8 <=? V "a$e") ;;
         "p" ::= A "mem" (V "$a") ;;
         "p$b" ::= A "mbase" (V "$a") ;;
         "p$e" ::= A "mend" (V "$a")) ;;
        CALL "free" [V "p" + 0, V "p$b", V "p$e"] ;;
        "i" ::= BV.add 64 (V "i") 1 ;;
        "$a" ::= V "l" + 16 ;;
        ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0))))))))) ;;
    ("$a" ::= V "l" + 0 ;;
     ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
     "a" ::= A "mem" (V "$a") ;;
     "a$b" ::= A "mbase" (V "$a") ;;
     "a$e" ::= A "mend" (V "$a")) ;;
    CALL "free" [V "a" + 0, V "a$b", V "a$e"]) ;;
  CALL "free" [V "l" + 0, V "l$b", V "l$e"]

def list_lookupBody : Cmd :=
  "i" ::= 0 ;;
  ("$a" ::= V "l" + 16 ;;
   ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHILE (V "i" <? V "x") (
    ("$a" ::= V "l" + 0 ;;
     ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
     "a" ::= A "mem" (V "$a") ;;
     "a$b" ::= A "mbase" (V "$a") ;;
     "a$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "a" + 8 * V "i" ;;
     ASSERT (V "a$b" <=? V "a" + 8 * V "i" &&? V "a" + 8 * V "i" + 8 <=? V "a$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    CALL "text_order" [V "p" + 0, V "p$b", V "p$e", V "s" + 0, V "s$b", V "s$e"] ;;
    WHEN (G "ret_text_order" ==? 0) (
      ("$a" ::= V "l" + 0 ;;
       ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
       "a" ::= A "mem" (V "$a") ;;
       "a$b" ::= A "mbase" (V "$a") ;;
       "a$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "a" + 8 * V "i" ;;
       ASSERT (V "a$b" <=? V "a" + 8 * V "i" &&? V "a" + 8 * V "i" + 8 <=? V "a$e") ;;
       "p" ::= A "mem" (V "$a") ;;
       "p$b" ::= A "mbase" (V "$a") ;;
       "p$e" ::= A "mend" (V "$a")) ;;
      (G "ret_list_lookup" ::= V "p" + 0 ;;
       G "ret_list_lookup$b" ::= V "p$b" ;;
       G "ret_list_lookup$e" ::= V "p$e") ;;
      RET) ;;
    "i" ::= BV.add 64 (V "i") 1 ;;
    "$a" ::= V "l" + 16 ;;
    ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  G "ret_list_lookup" ::= 0 ;;
  G "ret_list_lookup$b" ::= 0 ;;
  G "ret_list_lookup$e" ::= 0

def list_dropBody : Cmd :=
  "i" ::= 0 ;;
  ("$a" ::= V "l" + 16 ;;
   ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHILE (V "i" <? V "x") (
    ("$a" ::= V "l" + 0 ;;
     ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
     "a" ::= A "mem" (V "$a") ;;
     "a$b" ::= A "mbase" (V "$a") ;;
     "a$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "a" + 8 * V "i" ;;
     ASSERT (V "a$b" <=? V "a" + 8 * V "i" &&? V "a" + 8 * V "i" + 8 <=? V "a$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    CALL "text_order" [V "p" + 0, V "p$b", V "p$e", V "s" + 0, V "s$b", V "s$e"] ;;
    WHEN (G "ret_text_order" ==? 0) (
      WHEN (V "all" !=? 0) (
        ("$a" ::= V "l" + 0 ;;
         ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
         "a" ::= A "mem" (V "$a") ;;
         "a$b" ::= A "mbase" (V "$a") ;;
         "a$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "a" + 8 * V "i" ;;
         ASSERT (V "a$b" <=? V "a" + 8 * V "i" &&? V "a" + 8 * V "i" + 8 <=? V "a$e") ;;
         "p" ::= A "mem" (V "$a") ;;
         "p$b" ::= A "mbase" (V "$a") ;;
         "p$e" ::= A "mend" (V "$a")) ;;
        CALL "free" [V "p" + 0, V "p$b", V "p$e"]) ;;
      "j" ::= BV.add 64 (V "i") 1 ;;
      ("$a" ::= V "l" + 16 ;;
       ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      WHILE (V "j" <? V "x") (
        ("$a" ::= V "l" + 0 ;;
         ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
         "a" ::= A "mem" (V "$a") ;;
         "a$b" ::= A "mbase" (V "$a") ;;
         "a$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "a" + 8 * V "j" ;;
         ASSERT (V "a$b" <=? V "a" + 8 * V "j" &&? V "a" + 8 * V "j" + 8 <=? V "a$e") ;;
         "p" ::= A "mem" (V "$a") ;;
         "p$b" ::= A "mbase" (V "$a") ;;
         "p$e" ::= A "mend" (V "$a")) ;;
        ("$v" ::= V "p" ;;
         "$a" ::= V "a" + 8 * (V "j" - 1) ;;
         ASSERT (V "a$b" <=? V "a" + 8 * (V "j" - 1) &&? V "a" + 8 * (V "j" - 1) + 8 <=? V "a$e") ;;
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
        "j" ::= BV.add 64 (V "j") 1 ;;
        "$a" ::= V "l" + 16 ;;
        ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$a" ::= V "l" + 0 ;;
       ASSERT (V "l$b" <=? V "l" + 0 &&? V "l" + 0 + 8 <=? V "l$e") ;;
       "a" ::= A "mem" (V "$a") ;;
       "a$b" ::= A "mbase" (V "$a") ;;
       "a$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "l" + 16 ;;
       ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "x" ::= BV.sub 64 (V "x") 1 ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "l" + 16 ;;
       ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("z" ::= 0 ;;
       "z$b" ::= 0 ;;
       "z$e" ::= 0) ;;
      ("$v" ::= V "z" ;;
       "$a" ::= V "a" + 8 * V "x" ;;
       ASSERT (V "a$b" <=? V "a" + 8 * V "x" &&? V "a" + 8 * V "x" + 8 <=? V "a$e") ;;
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
      G "ret_list_drop" ::= 0 ;;
      RET) ;;
    "i" ::= BV.add 64 (V "i") 1 ;;
    "$a" ::= V "l" + 16 ;;
    ASSERT (V "l$b" <=? V "l" + 16 &&? V "l" + 16 + 8 <=? V "l$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  G "ret_list_drop" ::= -1 ;;
  RET

def text_orderBody : Cmd :=
  ("$a" ::= V "a" + 0 ;;
   ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 1 <=? V "a$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 1 <=? V "b$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "x" ==? V "y" &&? V "x" !=? 0) (
    ("a" ::= V "a" + 1 ;;
     "a$b" ::= V "a$b" ;;
     "a$e" ::= V "a$e") ;;
    ("b" ::= V "b" + 1 ;;
     "b$b" ::= V "b$b" ;;
     "b$e" ::= V "b$e") ;;
    ("$a" ::= V "a" + 0 ;;
     ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 1 <=? V "a$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "$a" ::= V "b" + 0 ;;
    ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 1 <=? V "b$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_text_order" ::= V "x" - V "y" ;;
  RET

def grow_arrayBody : Cmd :=
  WHEN ((V "n" >=? 4294967296 ||? V "size" >=? 4294967296) &&? V "n" >? 0 &&? BV.udiv 64 18446744073709551615 (V "n") <? V "size") (
    G "last_err" ::= 12 ;;
    (G "ret_grow_array" ::= 0 ;;
     G "ret_grow_array$b" ::= 0 ;;
     G "ret_grow_array$e" ::= 0) ;;
    RET) ;;
  CALL "realloc" [V "p" + 0, V "p$b", V "p$e", BV.mul 64 (V "size") (V "n")] ;;
  (G "ret_grow_array" ::= G "ret_realloc" + 0 ;;
   G "ret_grow_array$b" ::= G "ret_realloc$b" ;;
   G "ret_grow_array$e" ::= G "ret_realloc$e") ;;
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

/-- A growable list of strings: creation, adding, lookup, deletion and release
(`list_make`, `list_add`, `list_lookup`, `list_drop`, `list_release`). The
harness: one list, then operations until the input is used up, each an
operation byte `o` and a token, a 0-terminated copy of the next
`(o >> 2) % 16` input bytes (at most what is left): `o & 3` 0 or 1 adds the
token, 2 looks it up, 3 removes it (releasing the entry); then the list and
its strings are released. The list record is 24 bytes: the array of string
pointers at 0, its capacity at 8 and the count at 16. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_list_make" : GVar), ("ret_list_make$b" : GVar), ("ret_list_make$e" : GVar), ("ret_list_lookup" : GVar), ("ret_list_lookup$b" : GVar), ("ret_list_lookup$e" : GVar), ("ret_list_add" : GVar), ("ret_list_drop" : GVar), ("h_r2" : GVar), ("ret_digit_char" : GVar), ("ret_hex_char" : GVar), ("ret_upper_char" : GVar), ("ret_graph_char" : GVar), ("ret_ascii_char" : GVar), ("ret_lower_of" : GVar), ("ret_text_order" : GVar), ("ret_text_order_n" : GVar), ("last_err" : GVar), ("ret_seek_char" : GVar), ("ret_seek_char$b" : GVar), ("ret_seek_char$e" : GVar), ("ret_grow_array" : GVar), ("ret_grow_array$b" : GVar), ("ret_grow_array$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("ret_star_buf" : GVar), ("ret_star_buf$b" : GVar), ("ret_star_buf$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("h_k" : GVar), ("h_a" : GVar), ("h_x" : GVar)]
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
    (("main", proc [] ["tok", "tok$b", "tok$e", "i", "o", "l", "go", "$a", "$v"] mainBody) : PName × Proc),
    (("list_make", proc [] ["l", "l$b", "l$e", "a", "a$b", "a$e", "x", "$a", "$v"] list_makeBody) : PName × Proc),
    (("list_add", proc ["l", "l$b", "l$e", "s", "s$b", "s$e"] ["a", "a$b", "a$e", "nw", "nw$b", "nw$e", "x", "y", "$a", "$v"] list_addBody) : PName × Proc),
    (("list_release", proc ["l", "l$b", "l$e", "all"] ["a", "a$b", "a$e", "p", "p$b", "p$e", "i", "x", "$a", "$v"] list_releaseBody) : PName × Proc),
    (("list_lookup", proc ["l", "l$b", "l$e", "s", "s$b", "s$e"] ["a", "a$b", "a$e", "p", "p$b", "p$e", "i", "x", "$a", "$v"] list_lookupBody) : PName × Proc),
    (("list_drop", proc ["l", "l$b", "l$e", "s", "s$b", "s$e", "all"] ["a", "a$b", "a$e", "p", "p$b", "p$e", "z", "z$b", "z$e", "i", "j", "x", "$a", "$v"] list_dropBody) : PName × Proc),
    (("text_order", proc ["a", "a$b", "a$e", "b", "b$b", "b$e"] ["x", "y", "$a", "$v"] text_orderBody) : PName × Proc),
    (("grow_array", proc ["p", "p$b", "p$e", "n", "size"] ["$a", "$v"] grow_arrayBody) : PName × Proc),
    (("make_text", proc ["p", "p$b", "p$e", "k"] ["t", "t$b", "t$e", "$a", "$v"] make_textBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `16384` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 16384 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T8225
