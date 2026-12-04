/-
  memsafe benchmark `memsafe_541`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T541Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T541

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
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    CALL "calloc" [1, 648] ;;
    (G "h_ctx" ::= G "ret_calloc" + 0 ;;
     G "h_ctx$b" ::= G "ret_calloc$b" ;;
     G "h_ctx$e" ::= G "ret_calloc$e") ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= BV.band 8 (G "h_b") 1 ;;
     "$a" ::= G "h_ctx" + 56 ;;
     ASSERT (G "h_ctx$b" <=? G "h_ctx" + 56 &&? G "h_ctx" + 56 + 4 <=? G "h_ctx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    CALL "malloc" [24] ;;
    (G "h_cur" ::= G "ret_malloc" + 0 ;;
     G "h_cur$b" ::= G "ret_malloc$b" ;;
     G "h_cur$e" ::= G "ret_malloc$e") ;;
    (G "h_at" ::= G "$in" + 1 ;;
     G "h_at$b" ::= G "$in$b" ;;
     G "h_at$e" ::= G "$in$e") ;;
    ("$v" ::= G "h_at" ;;
     "$a" ::= G "h_cur" + 0 ;;
     ASSERT (G "h_cur$b" <=? G "h_cur" + 0 &&? G "h_cur" + 0 + 8 <=? G "h_cur$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "h_at$b" ;;
     "mend"⟦V "$a"⟧ ::= G "h_at$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= BV.sub 64 (G "$n") 1 ;;
     "$a" ::= G "h_cur" + 8 ;;
     ASSERT (G "h_cur$b" <=? G "h_cur" + 8 &&? G "h_cur" + 8 + 8 <=? G "h_cur$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= G "h_cur" + 16 ;;
     ASSERT (G "h_cur$b" <=? G "h_cur" + 16 &&? G "h_cur" + 16 + 4 <=? G "h_cur$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    CALL "malloc" [8] ;;
    (G "h_res" ::= G "ret_malloc" + 0 ;;
     G "h_res$b" ::= G "ret_malloc$b" ;;
     G "h_res$e" ::= G "ret_malloc$e") ;;
    CALL "malloc" [8] ;;
    (G "h_shift" ::= G "ret_malloc" + 0 ;;
     G "h_shift$b" ::= G "ret_malloc$b" ;;
     G "h_shift$e" ::= G "ret_malloc$e") ;;
    CALL "malloc" [4] ;;
    (G "h_bin" ::= G "ret_malloc" + 0 ;;
     G "h_bin$b" ::= G "ret_malloc$b" ;;
     G "h_bin$e" ::= G "ret_malloc$e") ;;
    CALL "malloc" [256] ;;
    (G "h_msg" ::= G "ret_malloc" + 0 ;;
     G "h_msg$b" ::= G "ret_malloc$b" ;;
     G "h_msg$e" ::= G "ret_malloc$e") ;;
    ("$v" ::= 1000000 ;;
     "$a" ::= G "h_res" + 0 ;;
     ASSERT (G "h_res$b" <=? G "h_res" + 0 &&? G "h_res" + 0 + 8 <=? G "h_res$e") ;;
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
     "$a" ::= G "h_shift" + 0 ;;
     ASSERT (G "h_shift$b" <=? G "h_shift" + 0 &&? G "h_shift" + 0 + 8 <=? G "h_shift$e") ;;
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
     "$a" ::= G "h_bin" + 0 ;;
     ASSERT (G "h_bin$b" <=? G "h_bin" + 0 &&? G "h_bin" + 0 + 4 <=? G "h_bin$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    CALL "scan_opts" [(G "h_ctx" + 0 : Expr), (G "h_ctx$b" : Expr), (G "h_ctx$e" : Expr), (G "h_cur" + 0 : Expr), (G "h_cur$b" : Expr), (G "h_cur$e" : Expr), (G "h_res" + 0 : Expr), (G "h_res$b" : Expr), (G "h_res$e" : Expr), (G "h_shift" + 0 : Expr), (G "h_shift$b" : Expr), (G "h_shift$e" : Expr), (G "h_bin" + 0 : Expr), (G "h_bin$b" : Expr), (G "h_bin$e" : Expr), (G "h_msg" + 0 : Expr), (G "h_msg$b" : Expr), (G "h_msg$e" : Expr)] ;;
    G "h_r" ::= G "ret_scan_opts")

def scan_optsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("ub" ::= G "ret_alloca" + 0 ;;
    "ub$b" ::= G "ret_alloca$b" ;;
    "ub$e" ::= G "ret_alloca$e") ;;
   "seen_unit" ::= 0 ;;
   "seen_shift" ::= 0 ;;
   "go" ::= 1 ;;
   ("$a" ::= V "cur" + 8 ;;
    ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
    "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHILE (V "go" ==? 1 &&? V "left" !=? 0) (
     CALL "take_tag" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "cur" + 0, V "cur$b", V "cur$e", V "msg" + 0, V "msg$b", V "msg$e"] ;;
     ("h" ::= G "ret_take_tag" + 0 ;;
      "h$b" ::= G "ret_take_tag$b" ;;
      "h$e" ::= G "ret_take_tag$e") ;;
     WHEN (V "h" ==? 0) (
       G "ret_scan_opts" ::= -1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     CALL "take_val" [V "cur" + 0, V "cur$b", V "cur$e", V "h" + 0, V "h$b", V "h$e", V "msg" + 0, V "msg$b", V "msg$e"] ;;
     ("body" ::= G "ret_take_val" + 0 ;;
      "body$b" ::= G "ret_take_val$b" ;;
      "body$e" ::= G "ret_take_val$e") ;;
     WHEN (V "body" ==? 0) (
       G "ret_scan_opts" ::= -1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "h" + 0 ;;
      ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 2 <=? V "h$e") ;;
      "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     IF (V "code" ==? 0) (
       ("$a" ::= V "h" + 2 ;;
        ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
        "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       WHEN (V "len" !=? 0) (
         ("$a" ::= V "h" + 2 ;;
          ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
          "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         CALL "put_msg" [V "msg" + 0, V "msg$b", V "msg$e"] ;;
         G "ret_scan_opts" ::= -1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       "go" ::= 0) (
       IF (V "code" ==? 9) (
         ("$a" ::= V "h" + 2 ;;
          ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
          "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         WHEN (V "len" !=? 1) (
           ("$a" ::= V "h" + 2 ;;
            ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
            "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
           CALL "put_msg" [V "msg" + 0, V "msg$b", V "msg$e"] ;;
           G "ret_scan_opts" ::= -1 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         WHEN (V "seen_unit" !=? 0) (
           CALL "put_msg" [V "msg" + 0, V "msg$b", V "msg$e"] ;;
           G "ret_scan_opts" ::= -1 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         "seen_unit" ::= 1 ;;
         CALL "memcpy" [V "ub" + 0, V "ub$b", V "ub$e", V "body" + 0, V "body$b", V "body$e", 1] ;;
         ("$a" ::= V "ub" + 0 ;;
          ASSERT (V "ub$b" <=? V "ub" + 0 &&? V "ub" + 0 + 1 <=? V "ub$e") ;;
          "u" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (BV.band 8 (V "u") 128 !=? 0) (
           ("$a" ::= V "ub" + 0 ;;
            ASSERT (V "ub$b" <=? V "ub" + 0 &&? V "ub" + 0 + 1 <=? V "ub$e") ;;
            "u" ::= A "mem" (V "$a") + 256 * 0) ;;
           "e" ::= BV.band 8 (V "u") 127 ;;
           WHEN (V "e" >? 63) (
             CALL "put_msg" [V "msg" + 0, V "msg$b", V "msg$e"] ;;
             G "ret_scan_opts" ::= -1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) ;;
           ("$v" ::= 1 ;;
            "$a" ::= V "binary" + 0 ;;
            ASSERT (V "binary$b" <=? V "binary" + 0 &&? V "binary" + 0 + 4 <=? V "binary$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP) ;;
           "$v" ::= BV.shl 64 1 (V "e") ;;
           "$a" ::= V "res" + 0 ;;
           ASSERT (V "res$b" <=? V "res" + 0 &&? V "res" + 0 + 8 <=? V "res$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
           "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
           "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
           "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
           SKIP) (
           ("$a" ::= V "ub" + 0 ;;
            ASSERT (V "ub$b" <=? V "ub" + 0 &&? V "ub" + 0 + 1 <=? V "ub$e") ;;
            "u" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "u" >? 19) (
             ("$a" ::= V "ub" + 0 ;;
              ASSERT (V "ub$b" <=? V "ub" + 0 &&? V "ub" + 0 + 1 <=? V "ub$e") ;;
              "u" ::= A "mem" (V "$a") + 256 * 0) ;;
             CALL "put_msg" [V "msg" + 0, V "msg$b", V "msg$e"] ;;
             G "ret_scan_opts" ::= -1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) ;;
           ("$v" ::= 0 ;;
            "$a" ::= V "binary" + 0 ;;
            ASSERT (V "binary$b" <=? V "binary" + 0 &&? V "binary" + 0 + 4 <=? V "binary$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP) ;;
           ("$v" ::= 1 ;;
            "$a" ::= V "res" + 0 ;;
            ASSERT (V "res$b" <=? V "res" + 0 &&? V "res" + 0 + 8 <=? V "res$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
            "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
            "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
            "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
            SKIP) ;;
           "i" ::= 0 ;;
           ("$a" ::= V "ub" + 0 ;;
            ASSERT (V "ub$b" <=? V "ub" + 0 &&? V "ub" + 0 + 1 <=? V "ub$e") ;;
            "u" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHILE (V "i" <? V "u") (
             ("$a" ::= V "res" + 0 ;;
              ASSERT (V "res$b" <=? V "res" + 0 &&? V "res" + 0 + 8 <=? V "res$e") ;;
              "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
             ("$v" ::= BV.mul 64 (V "x") 10 ;;
              "$a" ::= V "res" + 0 ;;
              ASSERT (V "res$b" <=? V "res" + 0 &&? V "res" + 0 + 8 <=? V "res$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
             "i" ::= BV.add 32 (V "i") 1 ;;
             "$a" ::= V "ub" + 0 ;;
             ASSERT (V "ub$b" <=? V "ub" + 0 &&? V "ub" + 0 + 1 <=? V "ub$e") ;;
             "u" ::= A "mem" (V "$a") + 256 * 0))) (
         WHEN (V "code" ==? 14) (
           ("$a" ::= V "h" + 2 ;;
            ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
            "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
           WHEN (V "len" !=? 8) (
             ("$a" ::= V "h" + 2 ;;
              ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
              "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             CALL "put_msg" [V "msg" + 0, V "msg$b", V "msg$e"] ;;
             G "ret_scan_opts" ::= -1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) ;;
           WHEN (V "seen_shift" !=? 0) (
             CALL "put_msg" [V "msg" + 0, V "msg$b", V "msg$e"] ;;
             G "ret_scan_opts" ::= -1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) ;;
           "seen_shift" ::= 1 ;;
           CALL "memcpy" [V "shift" + 0, V "shift$b", V "shift$e", V "body" + 0, V "body$b", V "body$e", 8] ;;
           ("$a" ::= V "ctx" + 56 ;;
            ASSERT (V "ctx$b" <=? V "ctx" + 56 &&? V "ctx" + 56 + 4 <=? V "ctx$e") ;;
            "flip" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           WHEN (V "flip" !=? 0) (
             (("$a" ::= V "shift" + 0 ;;
               ASSERT (V "shift$b" <=? V "shift" + 0 &&? V "shift" + 0 + 8 <=? V "shift$e") ;;
               "r0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              ("$a" ::= V "shift" + 0 ;;
               ASSERT (V "shift$b" <=? V "shift" + 0 &&? V "shift" + 0 + 8 <=? V "shift$e") ;;
               "r1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              ("$a" ::= V "shift" + 0 ;;
               ASSERT (V "shift$b" <=? V "shift" + 0 &&? V "shift" + 0 + 8 <=? V "shift$e") ;;
               "r2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              ("$a" ::= V "shift" + 0 ;;
               ASSERT (V "shift$b" <=? V "shift" + 0 &&? V "shift" + 0 + 8 <=? V "shift$e") ;;
               "r3" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              ("$a" ::= V "shift" + 0 ;;
               ASSERT (V "shift$b" <=? V "shift" + 0 &&? V "shift" + 0 + 8 <=? V "shift$e") ;;
               "r4" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              ("$a" ::= V "shift" + 0 ;;
               ASSERT (V "shift$b" <=? V "shift" + 0 &&? V "shift" + 0 + 8 <=? V "shift$e") ;;
               "r5" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              ("$a" ::= V "shift" + 0 ;;
               ASSERT (V "shift$b" <=? V "shift" + 0 &&? V "shift" + 0 + 8 <=? V "shift$e") ;;
               "r6" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              ("$a" ::= V "shift" + 0 ;;
               ASSERT (V "shift$b" <=? V "shift" + 0 &&? V "shift" + 0 + 8 <=? V "shift$e") ;;
               "r7" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
              SKIP) ;;
             "$v" ::= BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 (BV.bor 64 0 (BV.shl 64 (BV.band 64 (V "r0") 255) 56)) (BV.shl 64 (BV.band 64 (V "r1") 65280) 40)) (BV.shl 64 (BV.band 64 (V "r2") 16711680) 24)) (BV.shl 64 (BV.band 64 (V "r3") 4278190080) 8)) (BV.lshr 64 (BV.band 64 (V "r4") 1095216660480) 8)) (BV.lshr 64 (BV.band 64 (V "r5") 280375465082880) 24)) (BV.lshr 64 (BV.band 64 (V "r6") 71776119061217280) 40)) (BV.lshr 64 (BV.band 64 (V "r7") 18374686479671623680) 56) ;;
             "$a" ::= V "shift" + 0 ;;
             ASSERT (V "shift$b" <=? V "shift" + 0 &&? V "shift" + 0 + 8 <=? V "shift$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
             "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
             "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
             "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
             SKIP)))) ;;
     WHEN (V "go" ==? 1) (
       "$a" ::= V "cur" + 8 ;;
       ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
       "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0))))))))) ;;
   G "ret_scan_opts" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def take_tagBody : Cmd :=
  CALL "take_bytes" [V "cur" + 0, V "cur$b", V "cur$e", 4, V "msg" + 0, V "msg$b", V "msg$e"] ;;
  ("h" ::= G "ret_take_bytes" + 0 ;;
   "h$b" ::= G "ret_take_bytes$b" ;;
   "h$e" ::= G "ret_take_bytes$e") ;;
  WHEN (V "h" ==? 0) (
    (G "ret_take_tag" ::= 0 ;;
     G "ret_take_tag$b" ::= 0 ;;
     G "ret_take_tag$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "ctx" + 56 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 56 &&? V "ctx" + 56 + 4 <=? V "ctx$e") ;;
   "flip" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "flip" !=? 0) (
    ((("$a" ::= V "h" + 0 ;;
       ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 2 <=? V "h$e") ;;
       "r0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "h" + 0 ;;
       ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 2 <=? V "h$e") ;;
       "r1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      SKIP) ;;
     "$v" ::= BV.bor 16 (BV.bor 16 0 (BV.shl 16 (BV.band 16 (V "r0") 255) 8)) (BV.lshr 16 (BV.band 16 (V "r1") 65280) 8) ;;
     "$a" ::= V "h" + 0 ;;
     ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 2 <=? V "h$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    (("$a" ::= V "h" + 2 ;;
      ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
      "r0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("$a" ::= V "h" + 2 ;;
      ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
      "r1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     SKIP) ;;
    "$v" ::= BV.bor 16 (BV.bor 16 0 (BV.shl 16 (BV.band 16 (V "r0") 255) 8)) (BV.lshr 16 (BV.band 16 (V "r1") 65280) 8) ;;
    "$a" ::= V "h" + 2 ;;
    ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
  (G "ret_take_tag" ::= V "h" + 0 ;;
   G "ret_take_tag$b" ::= V "h$b" ;;
   G "ret_take_tag$e" ::= V "h$e") ;;
  RET

def take_valBody : Cmd :=
  ("$a" ::= V "h" + 2 ;;
   ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 2 <=? V "h$e") ;;
   "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "len" ::= BV.mul 64 (BV.udiv 64 (BV.add 64 (V "len") 3) 4) 4 ;;
  CALL "take_bytes" [V "cur" + 0, V "cur$b", V "cur$e", V "len", V "msg" + 0, V "msg$b", V "msg$e"] ;;
  (G "ret_take_val" ::= G "ret_take_bytes" + 0 ;;
   G "ret_take_val$b" ::= G "ret_take_bytes$b" ;;
   G "ret_take_val$e" ::= G "ret_take_bytes$e") ;;
  RET

def take_bytesBody : Cmd :=
  ("$a" ::= V "cur" + 8 ;;
   ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
   "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "left" <? V "k") (
    ("$a" ::= V "cur" + 16 ;;
     ASSERT (V "cur$b" <=? V "cur" + 16 &&? V "cur" + 16 + 4 <=? V "cur$e") ;;
     "kind" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    CALL "put_msg" [V "msg" + 0, V "msg$b", V "msg$e"] ;;
    (G "ret_take_bytes" ::= 0 ;;
     G "ret_take_bytes$b" ::= 0 ;;
     G "ret_take_bytes$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
   "at" ::= A "mem" (V "$a") ;;
   "at$b" ::= A "mbase" (V "$a") ;;
   "at$e" ::= A "mend" (V "$a")) ;;
  ("at" ::= V "at" + V "k" ;;
   "at$b" ::= V "at$b" ;;
   "at$e" ::= V "at$e") ;;
  ("$v" ::= V "at" ;;
   "$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 8 <=? V "cur$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "at$b" ;;
   "mend"⟦V "$a"⟧ ::= V "at$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "cur" + 8 ;;
   ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
   "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.sub 64 (V "left") (V "k") ;;
   "$a" ::= V "cur" + 8 ;;
   ASSERT (V "cur$b" <=? V "cur" + 8 &&? V "cur" + 8 + 8 <=? V "cur$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_take_bytes" ::= V "d" + 0 ;;
   G "ret_take_bytes$b" ::= V "d$b" ;;
   G "ret_take_bytes$e" ::= V "d$e") ;;
  RET

def put_msgBody : Cmd :=
  ASSERT (V "msg$b" <=? V "msg" + 0 &&? V "msg" + 0 + 256 <=? V "msg$e")

/-- The option walk of a record of a capture format: `scan_opts(ctx, cur,
res, shift, binary, msg)` reads options from the cursor `cur` until it is
empty or an end option is met, and returns 0, or -1 on a malformed option.

* The cursor `cur` is 24 bytes: a pointer to the next byte (`CUR_AT`, 8
 bytes), the number of bytes left (`CUR_LEFT`, 64-bit) and the record kind
 (`CUR_KIND`, 32-bit). `take_bytes(cur, k, msg)` returns the pointer and
 steps the cursor past `k` bytes, or writes a message to `msg` and returns
 NULL when fewer than `k` are left.
* An option is a 4-byte header, a 16-bit code (at 0) and a 16-bit length (at
 2), then a body of that length padded to a multiple of 4
 (`take_tag`, `take_val`). When the 32-bit flag at `CTX_FLIP` of
 the context object `ctx` is set, the header's two fields are byte-reversed
 in place (a reversal reads its field once per byte).
* Code 0 ends the walk (its length must be 0). Code 9 (length 1, at most
 once) sets the time unit: a byte whose bit 7 selects a power of 2 (the low 7
 bits the exponent, at most 63) or else a power of 10 (exponent at most 19);
 `*res` (64-bit) gets the power, `*binary` (32-bit) which base. Code 14
 (length 8, at most once) copies the body to `*shift` (64-bit), byte-reversed
 when the flag is set. Other codes are skipped.
* `put_msg(msg)` stands for the formatting of an error message into the
 `MSG_CAP`-byte buffer `msg`: it checks that the whole buffer is there,
 since the formatted text may fill it.
* Harness: the flag is bit 0 of the first input byte, the cursor covers the
 rest of the input; the context (`CTX_SIZE` bytes, zeroed), the cursor, the
 three results (preset to 1000000, 0, 0) and the message buffer are fresh
 heap objects. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_take_bytes" : GVar), ("ret_take_bytes$b" : GVar), ("ret_take_bytes$e" : GVar), ("ret_take_tag" : GVar), ("ret_take_tag$b" : GVar), ("ret_take_tag$e" : GVar), ("ret_take_val" : GVar), ("ret_take_val$b" : GVar), ("ret_take_val$e" : GVar), ("ret_scan_opts" : GVar), ("h_short" : GVar), ("h_b" : GVar), ("h_r" : GVar), ("h_ctx" : GVar), ("h_ctx$b" : GVar), ("h_ctx$e" : GVar), ("h_cur" : GVar), ("h_cur$b" : GVar), ("h_cur$e" : GVar), ("h_at" : GVar), ("h_at$b" : GVar), ("h_at$e" : GVar), ("h_res" : GVar), ("h_res$b" : GVar), ("h_res$e" : GVar), ("h_shift" : GVar), ("h_shift$b" : GVar), ("h_shift$e" : GVar), ("h_bin" : GVar), ("h_bin$b" : GVar), ("h_bin$e" : GVar), ("h_msg" : GVar), ("h_msg$b" : GVar), ("h_msg$e" : GVar)]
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
    (("main", proc [] ["$a", "$v"] mainBody) : PName × Proc),
    (("scan_opts", proc [("ctx" : Var), ("ctx$b" : Var), ("ctx$e" : Var), ("cur" : Var), ("cur$b" : Var), ("cur$e" : Var), ("res" : Var), ("res$b" : Var), ("res$e" : Var), ("shift" : Var), ("shift$b" : Var), ("shift$e" : Var), ("binary" : Var), ("binary$b" : Var), ("binary$e" : Var), ("msg" : Var), ("msg$b" : Var), ("msg$e" : Var)] [("left" : Var), ("code" : Var), ("len" : Var), ("seen_unit" : Var), ("seen_shift" : Var), ("u" : Var), ("e" : Var), ("i" : Var), ("x" : Var), ("flip" : Var), ("go" : Var), ("h" : Var), ("h$b" : Var), ("h$e" : Var), ("body" : Var), ("body$b" : Var), ("body$e" : Var), ("ub" : Var), ("ub$b" : Var), ("ub$e" : Var), ("r0" : Var), ("r1" : Var), ("r2" : Var), ("r3" : Var), ("r4" : Var), ("r5" : Var), ("r6" : Var), ("r7" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] scan_optsBody) : PName × Proc),
    (("take_tag", proc ["ctx", "ctx$b", "ctx$e", "cur", "cur$b", "cur$e", "msg", "msg$b", "msg$e"] ["flip", "h", "h$b", "h$e", "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "$a", "$v"] take_tagBody) : PName × Proc),
    (("take_val", proc ["cur", "cur$b", "cur$e", "h", "h$b", "h$e", "msg", "msg$b", "msg$e"] ["len", "$a", "$v"] take_valBody) : PName × Proc),
    (("take_bytes", proc ["cur", "cur$b", "cur$e", "k", "msg", "msg$b", "msg$e"] ["left", "kind", "d", "d$b", "d$e", "at", "at$b", "at$e", "$a", "$v"] take_bytesBody) : PName × Proc),
    (("put_msg", proc ["msg", "msg$b", "msg$e"] ["$a", "$v"] put_msgBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T541
