/-
  memsafe benchmark `memsafe_008`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T008Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND curl
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T008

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
  (CALL "galloc" [8] ;;
   (G "g_sig" ::= G "ret_galloc" + 0 ;;
    G "g_sig$b" ::= G "ret_galloc$b" ;;
    G "g_sig$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 78 ;;
    "$a" ::= G "g_sig" + 0 ;;
    ASSERT (G "g_sig$b" <=? G "g_sig" + 0 &&? G "g_sig" + 0 + 1 <=? G "g_sig$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 84 ;;
    "$a" ::= G "g_sig" + 1 ;;
    ASSERT (G "g_sig$b" <=? G "g_sig" + 1 &&? G "g_sig" + 1 + 1 <=? G "g_sig$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 76 ;;
    "$a" ::= G "g_sig" + 2 ;;
    ASSERT (G "g_sig$b" <=? G "g_sig" + 2 &&? G "g_sig" + 2 + 1 <=? G "g_sig$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 77 ;;
    "$a" ::= G "g_sig" + 3 ;;
    ASSERT (G "g_sig$b" <=? G "g_sig" + 3 &&? G "g_sig" + 3 + 1 <=? G "g_sig$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 83 ;;
    "$a" ::= G "g_sig" + 4 ;;
    ASSERT (G "g_sig$b" <=? G "g_sig" + 4 &&? G "g_sig" + 4 + 1 <=? G "g_sig$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 83 ;;
    "$a" ::= G "g_sig" + 5 ;;
    ASSERT (G "g_sig$b" <=? G "g_sig" + 5 &&? G "g_sig" + 5 + 1 <=? G "g_sig$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 80 ;;
    "$a" ::= G "g_sig" + 6 ;;
    ASSERT (G "g_sig$b" <=? G "g_sig" + 6 &&? G "g_sig" + 6 + 1 <=? G "g_sig$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "g_sig" + 7 ;;
    ASSERT (G "g_sig$b" <=? G "g_sig" + 7 &&? G "g_sig" + 7 + 1 <=? G "g_sig$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "galloc" [4] ;;
   (G "g_kind" ::= G "ret_galloc" + 0 ;;
    G "g_kind$b" ::= G "ret_galloc$b" ;;
    G "g_kind$e" ::= G "ret_galloc$e") ;;
   "$v" ::= 2 ;;
   "$a" ::= G "g_kind" + 0 ;;
   ASSERT (G "g_kind$b" <=? G "g_kind" + 0 &&? G "g_kind" + 0 + 1 <=? G "g_kind$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  CALL "malloc" [24] ;;
  (G "h_ref" ::= G "ret_malloc" + 0 ;;
   G "h_ref$b" ::= G "ret_malloc$b" ;;
   G "h_ref$e" ::= G "ret_malloc$e") ;;
  CALL "ref_init" [G "h_ref" + 0, G "h_ref$b", G "h_ref$e"] ;;
  CALL "ref_assign" [G "h_ref" + 0, G "h_ref$b", G "h_ref$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n", 0, 0, 0] ;;
  CALL "calloc" [1, 24] ;;
  (G "h_ctx" ::= G "ret_calloc" + 0 ;;
   G "h_ctx$b" ::= G "ret_calloc$b" ;;
   G "h_ctx$e" ::= G "ret_calloc$e") ;;
  CALL "read_reply" [0, 0, 0, G "h_ref" + 0, G "h_ref$b", G "h_ref$e", G "h_ctx" + 0, G "h_ctx$b", G "h_ctx$e"]

def get_u16Body : Cmd :=
  ("$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
   "b0" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "buf" + 1 ;;
   ASSERT (V "buf$b" <=? V "buf" + 1 &&? V "buf" + 1 + 1 <=? V "buf$e") ;;
   "b1" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_get_u16" ::= BV.cast 16 (BV.bor 32 (V "b0") (BV.shl 32 (V "b1") 8)) ;;
  RET

def get_u32Body : Cmd :=
  ("$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
   "b0" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "buf" + 1 ;;
   ASSERT (V "buf$b" <=? V "buf" + 1 &&? V "buf" + 1 + 1 <=? V "buf$e") ;;
   "b1" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "buf" + 2 ;;
   ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 1 <=? V "buf$e") ;;
   "b2" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "buf" + 3 ;;
   ASSERT (V "buf$b" <=? V "buf" + 3 &&? V "buf" + 3 + 1 <=? V "buf$e") ;;
   "b3" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_get_u32" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (V "b0") (BV.shl 32 (V "b1") 8)) (BV.shl 32 (V "b2") 16)) (BV.shl 32 (V "b3") 24) ;;
  RET

def ref_initBody : Cmd :=
  ("nul" ::= 0 ;;
   "nul$b" ::= 0 ;;
   "nul$e" ::= 0) ;;
  ("$v" ::= V "nul" ;;
   "$a" ::= V "br" + 0 ;;
   ASSERT (V "br$b" <=? V "br" + 0 &&? V "br" + 0 + 8 <=? V "br$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "nul$b" ;;
   "mend"⟦V "$a"⟧ ::= V "nul$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "nul" ;;
   "$a" ::= V "br" + 8 ;;
   ASSERT (V "br$b" <=? V "br" + 8 &&? V "br" + 8 + 8 <=? V "br$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "nul$b" ;;
   "mend"⟦V "$a"⟧ ::= V "nul$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "br" + 16 ;;
  ASSERT (V "br$b" <=? V "br" + 16 &&? V "br" + 16 + 8 <=? V "br$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def ref_releaseBody : Cmd :=
  ("$a" ::= V "br" + 8 ;;
   ASSERT (V "br$b" <=? V "br" + 8 &&? V "br" + 8 + 8 <=? V "br$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "p" !=? 0) (
    ("$a" ::= V "br" + 0 ;;
     ASSERT (V "br$b" <=? V "br" + 0 &&? V "br" + 0 + 8 <=? V "br$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "d" !=? 0) STOP) ;;
  ("nul" ::= 0 ;;
   "nul$b" ::= 0 ;;
   "nul$e" ::= 0) ;;
  ("$v" ::= V "nul" ;;
   "$a" ::= V "br" + 0 ;;
   ASSERT (V "br$b" <=? V "br" + 0 &&? V "br" + 0 + 8 <=? V "br$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "nul$b" ;;
   "mend"⟦V "$a"⟧ ::= V "nul$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "nul" ;;
   "$a" ::= V "br" + 8 ;;
   ASSERT (V "br$b" <=? V "br" + 8 &&? V "br" + 8 + 8 <=? V "br$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "nul$b" ;;
   "mend"⟦V "$a"⟧ ::= V "nul$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "br" + 16 ;;
  ASSERT (V "br$b" <=? V "br" + 16 &&? V "br" + 16 + 8 <=? V "br$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def ref_assignBody : Cmd :=
  CALL "ref_release" [V "br" + 0, V "br$b", V "br$e"] ;;
  ("$v" ::= V "ptr" ;;
   "$a" ::= V "br" + 8 ;;
   ASSERT (V "br$b" <=? V "br" + 8 &&? V "br" + 8 + 8 <=? V "br$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "ptr$b" ;;
   "mend"⟦V "$a"⟧ ::= V "ptr$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "len" ;;
   "$a" ::= V "br" + 16 ;;
   ASSERT (V "br$b" <=? V "br" + 16 &&? V "br" + 16 + 8 <=? V "br$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  "$v" ::= V "fin" ;;
  "$a" ::= V "br" + 0 ;;
  ASSERT (V "br$b" <=? V "br" + 0 &&? V "br" + 0 + 8 <=? V "br$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "fin$b" ;;
  "mend"⟦V "$a"⟧ ::= V "fin$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def ref_bytesBody : Cmd :=
  ("$a" ::= V "br" + 8 ;;
   ASSERT (V "br$b" <=? V "br" + 8 &&? V "br" + 8 + 8 <=? V "br$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  (G "ret_ref_bytes" ::= V "p" + 0 ;;
   G "ret_ref_bytes$b" ::= V "p$b" ;;
   G "ret_ref_bytes$e" ::= V "p$e") ;;
  RET

def ref_sizeBody : Cmd :=
  ("$a" ::= V "br" + 16 ;;
   ASSERT (V "br$b" <=? V "br" + 16 &&? V "br" + 16 + 8 <=? V "br$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  G "ret_ref_size" ::= V "l" ;;
  RET

def dup_bytesBody : Cmd :=
  CALL "malloc" [V "length"] ;;
  ("buffer" ::= G "ret_malloc" + 0 ;;
   "buffer$b" ::= G "ret_malloc$b" ;;
   "buffer$e" ::= G "ret_malloc$e") ;;
  WHEN (V "buffer" ==? 0) (
    (G "ret_dup_bytes" ::= V "buffer" + 0 ;;
     G "ret_dup_bytes$b" ::= V "buffer$b" ;;
     G "ret_dup_bytes$e" ::= V "buffer$e") ;;
    RET) ;;
  CALL "memcpy" [V "buffer" + 0, V "buffer$b", V "buffer$e", V "src" + 0, V "src$b", V "src$e", V "length"] ;;
  (G "ret_dup_bytes" ::= V "buffer" + 0 ;;
   G "ret_dup_bytes$b" ::= V "buffer$b" ;;
   G "ret_dup_bytes$e" ::= V "buffer$e") ;;
  RET

def read_extraBody : Cmd :=
  "ext_len" ::= 0 ;;
  "ext_off" ::= 0 ;;
  CALL "ref_bytes" [V "msg_ref" + 0, V "msg_ref$b", V "msg_ref$e"] ;;
  ("msg" ::= G "ret_ref_bytes" + 0 ;;
   "msg$b" ::= G "ret_ref_bytes$b" ;;
   "msg$e" ::= G "ret_ref_bytes$e") ;;
  CALL "ref_size" [V "msg_ref" + 0, V "msg_ref$b", V "msg_ref$e"] ;;
  "msg_size" ::= G "ret_ref_size" ;;
  WHEN (V "msg_size" >=? 48) (
    CALL "get_u16" [V "msg" + 40, V "msg$b", V "msg$e"] ;;
    "ext_len" ::= G "ret_get_u16" ;;
    CALL "get_u32" [V "msg" + 44, V "msg$b", V "msg$e"] ;;
    "ext_off" ::= G "ret_get_u32" ;;
    WHEN (V "ext_len" >? 0) (
      WHEN (V "msg_size" <? V "ext_off" ||? V "msg_size" <? BV.add 32 (V "ext_off") (V "ext_len") ||? V "ext_off" <? 48) (
        G "ret_read_extra" ::= 61 ;;
        RET) ;;
      ("$a" ::= V "ctx" + 16 ;;
       ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
       "earlier" ::= A "mem" (V "$a") ;;
       "earlier$b" ::= A "mbase" (V "$a") ;;
       "earlier$e" ::= A "mend" (V "$a")) ;;
      CALL "free" [V "earlier" + 0, V "earlier$b", V "earlier$e"] ;;
      CALL "dup_bytes" [V "msg" + V "ext_off", V "msg$b", V "msg$e", V "ext_len"] ;;
      ("$v" ::= G "ret_dup_bytes" ;;
       "$a" ::= V "ctx" + 16 ;;
       ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
       "mbase"⟦V "$a"⟧ ::= G "ret_dup_bytes$b" ;;
       "mend"⟦V "$a"⟧ ::= G "ret_dup_bytes$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$a" ::= V "ctx" + 16 ;;
       ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
       "t" ::= A "mem" (V "$a") ;;
       "t$b" ::= A "mbase" (V "$a") ;;
       "t$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "t" ==? 0) (
        G "ret_read_extra" ::= 27 ;;
        RET))) ;;
  ("$v" ::= V "ext_len" ;;
   "$a" ::= V "ctx" + 12 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 12 &&? V "ctx" + 12 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_read_extra" ::= 0 ;;
  RET

def read_replyBody : Cmd :=
  "result" ::= 0 ;;
  CALL "ref_bytes" [V "msg_ref" + 0, V "msg_ref$b", V "msg_ref$e"] ;;
  ("msg" ::= G "ret_ref_bytes" + 0 ;;
   "msg$b" ::= G "ret_ref_bytes$b" ;;
   "msg$e" ::= G "ret_ref_bytes$e") ;;
  CALL "ref_size" [V "msg_ref" + 0, V "msg_ref$b", V "msg_ref$e"] ;;
  "msg_size" ::= G "ret_ref_size" ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  WHEN (V "msg_size" <? 32) (
    G "ret_read_reply" ::= 61 ;;
    RET) ;;
  CALL "memcmp" [V "msg" + 0, V "msg$b", V "msg$e", G "g_sig" + 0, G "g_sig$b", G "g_sig$e", 8] ;;
  WHEN (G "ret_memcmp" !=? 0) (
    G "ret_read_reply" ::= 61 ;;
    RET) ;;
  CALL "memcmp" [V "msg" + 8, V "msg$b", V "msg$e", G "g_kind" + 0, G "g_kind$b", G "g_kind$e", 4] ;;
  WHEN (G "ret_memcmp" !=? 0) (
    G "ret_read_reply" ::= 61 ;;
    RET) ;;
  CALL "get_u32" [V "msg" + 20, V "msg$b", V "msg$e"] ;;
  ("$v" ::= G "ret_get_u32" ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  CALL "memcpy" [V "ctx" + 4, V "ctx$b", V "ctx$e", V "msg" + 24, V "msg$b", V "msg$e", 8] ;;
  ("$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 4 <=? V "ctx$e") ;;
   "fl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (BV.band 32 (V "fl") 8388608 !=? 0) (
    CALL "read_extra" [V "data" + 0, V "data$b", V "data$e", V "msg_ref" + 0, V "msg_ref$b", V "msg_ref$e", V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
    "result" ::= G "ret_read_extra" ;;
    WHEN (V "result" !=? 0) (
      G "ret_read_reply" ::= V "result" ;;
      RET)) ;;
  G "ret_read_reply" ::= V "result" ;;
  RET

/-- A decoder of a binary reply message held in a reference record (data pointer
and size): it checks the size, an 8-byte signature and a 4-byte kind, reads a
flag word and an 8-byte key into a context record, and, when a flag bit
announces it, copies an extra block given by a 16-bit length and a 32-bit
offset. `offset + length` is computed in 32 bits (it wraps) before the
comparison with the 64-bit message size. Diagnostics are no-ops.

Layouts (LP64): reference record, 24 bytes: release hook 0, data 8, size 16.
Context, 24 bytes: flags 0, key 4 (8 bytes), extra length 12 (32-bit), extra
block pointer 16. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_get_u16" : GVar), ("ret_get_u32" : GVar), ("ret_ref_size" : GVar), ("ret_read_extra" : GVar), ("ret_read_reply" : GVar), ("ret_ref_bytes" : GVar), ("ret_ref_bytes$b" : GVar), ("ret_ref_bytes$e" : GVar), ("ret_dup_bytes" : GVar), ("ret_dup_bytes$b" : GVar), ("ret_dup_bytes$e" : GVar), ("g_sig" : GVar), ("g_sig$b" : GVar), ("g_sig$e" : GVar), ("g_kind" : GVar), ("g_kind$b" : GVar), ("g_kind$e" : GVar), ("h_ref" : GVar), ("h_ref$b" : GVar), ("h_ref$e" : GVar), ("h_ctx" : GVar), ("h_ctx$b" : GVar), ("h_ctx$e" : GVar)]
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
    (("main", proc [] ["nul", "nul$b", "nul$e", "$a", "$v"] mainBody) : PName × Proc),
    (("get_u16", proc ["buf", "buf$b", "buf$e"] ["b0", "b1", "$a", "$v"] get_u16Body) : PName × Proc),
    (("get_u32", proc ["buf", "buf$b", "buf$e"] ["b0", "b1", "b2", "b3", "$a", "$v"] get_u32Body) : PName × Proc),
    (("ref_init", proc ["br", "br$b", "br$e"] ["nul", "nul$b", "nul$e", "$a", "$v"] ref_initBody) : PName × Proc),
    (("ref_release", proc ["br", "br$b", "br$e"] ["nul", "nul$b", "nul$e", "p", "p$b", "p$e", "d", "d$b", "d$e", "$a", "$v"] ref_releaseBody) : PName × Proc),
    (("ref_assign", proc ["br", "br$b", "br$e", "ptr", "ptr$b", "ptr$e", "len", "fin", "fin$b", "fin$e"] ["$a", "$v"] ref_assignBody) : PName × Proc),
    (("ref_bytes", proc ["br", "br$b", "br$e"] ["p", "p$b", "p$e", "$a", "$v"] ref_bytesBody) : PName × Proc),
    (("ref_size", proc ["br", "br$b", "br$e"] ["l", "$a", "$v"] ref_sizeBody) : PName × Proc),
    (("dup_bytes", proc ["src", "src$b", "src$e", "length"] ["buffer", "buffer$b", "buffer$e", "$a", "$v"] dup_bytesBody) : PName × Proc),
    (("read_extra", proc ["data", "data$b", "data$e", "msg_ref", "msg_ref$b", "msg_ref$e", "ctx", "ctx$b", "ctx$e"] ["msg", "msg$b", "msg$e", "earlier", "earlier$b", "earlier$e", "t", "t$b", "t$e", "ext_len", "ext_off", "msg_size", "$a", "$v"] read_extraBody) : PName × Proc),
    (("read_reply", proc ["data", "data$b", "data$e", "msg_ref", "msg_ref$b", "msg_ref$e", "ctx", "ctx$b", "ctx$e"] ["msg", "msg$b", "msg$e", "result", "msg_size", "fl", "$a", "$v"] read_replyBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T008
