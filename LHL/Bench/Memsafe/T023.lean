/-
  memsafe benchmark `memsafe_023`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T023Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND curl
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T023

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
  CALL "galloc" [8] ;;
  (G "g_src" ::= G "ret_galloc" + 0 ;;
   G "g_src$b" ::= G "ret_galloc$b" ;;
   G "g_src$e" ::= G "ret_galloc$e") ;;
  CALL "galloc" [8] ;;
  (G "g_src_len" ::= G "ret_galloc" + 0 ;;
   G "g_src_len$b" ::= G "ret_galloc$b" ;;
   G "g_src_len$e" ::= G "ret_galloc$e") ;;
  ("$v" ::= G "$in" ;;
   "$a" ::= G "g_src" + 0 ;;
   ASSERT (G "g_src$b" <=? G "g_src" + 0 &&? G "g_src" + 0 + 8 <=? G "g_src$e") ;;
   "mbase"⟦V "$a"⟧ ::= G "$in$b" ;;
   "mend"⟦V "$a"⟧ ::= G "$in$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= G "$n" ;;
   "$a" ::= G "g_src_len" + 0 ;;
   ASSERT (G "g_src_len$b" <=? G "g_src_len" + 0 &&? G "g_src_len" + 0 + 8 <=? G "g_src_len$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  CALL "malloc" [2] ;;
  (G "h_msg" ::= G "ret_malloc" + 0 ;;
   G "h_msg$b" ::= G "ret_malloc$b" ;;
   G "h_msg$e" ::= G "ret_malloc$e") ;;
  ("$v" ::= 120 ;;
   "$a" ::= G "h_msg" + 0 ;;
   ASSERT (G "h_msg$b" <=? G "h_msg" + 0 &&? G "h_msg" + 0 + 1 <=? G "h_msg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= G "h_msg" + 1 ;;
   ASSERT (G "h_msg$b" <=? G "h_msg" + 1 &&? G "h_msg" + 1 + 1 <=? G "h_msg$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  CALL "calloc" [1, 32] ;;
  (G "h_ctx" ::= G "ret_calloc" + 0 ;;
   G "h_ctx$b" ::= G "ret_calloc$b" ;;
   G "h_ctx$e" ::= G "ret_calloc$e") ;;
  CALL "read_reply" [0, 0, 0, G "h_msg" + 0, G "h_msg$b", G "h_msg$e", G "h_ctx" + 0, G "h_ctx$b", G "h_ctx$e"]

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

def unwrap_textBody : Cmd :=
  ("nul" ::= 0 ;;
   "nul$b" ::= 0 ;;
   "nul$e" ::= 0) ;;
  ("$v" ::= V "nul" ;;
   "$a" ::= V "out_p" + 0 ;;
   ASSERT (V "out_p$b" <=? V "out_p" + 0 &&? V "out_p" + 0 + 8 <=? V "out_p$e") ;;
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
  ("$v" ::= 0 ;;
   "$a" ::= V "out_n" + 0 ;;
   ASSERT (V "out_n$b" <=? V "out_n" + 0 &&? V "out_n" + 0 + 8 <=? V "out_n$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= G "g_src_len" + 0 ;;
   ASSERT (G "g_src_len$b" <=? G "g_src_len" + 0 &&? G "g_src_len" + 0 + 8 <=? G "g_src_len$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "k" ==? 0) (
    G "ret_unwrap_text" ::= 61 ;;
    RET) ;;
  ("$a" ::= G "g_src_len" + 0 ;;
   ASSERT (G "g_src_len$b" <=? G "g_src_len" + 0 &&? G "g_src_len" + 0 + 8 <=? G "g_src_len$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "malloc" [V "k"] ;;
  ("copy" ::= G "ret_malloc" + 0 ;;
   "copy$b" ::= G "ret_malloc$b" ;;
   "copy$e" ::= G "ret_malloc$e") ;;
  WHEN (V "copy" ==? 0) (
    G "ret_unwrap_text" ::= 27 ;;
    RET) ;;
  ("$a" ::= G "g_src" + 0 ;;
   ASSERT (G "g_src$b" <=? G "g_src" + 0 &&? G "g_src" + 0 + 8 <=? G "g_src$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= G "g_src_len" + 0 ;;
   ASSERT (G "g_src_len$b" <=? G "g_src_len" + 0 &&? G "g_src_len" + 0 + 8 <=? G "g_src_len$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "memcpy" [V "copy" + 0, V "copy$b", V "copy$e", V "s" + 0, V "s$b", V "s$e", V "k"] ;;
  ("$v" ::= V "copy" ;;
   "$a" ::= V "out_p" + 0 ;;
   ASSERT (V "out_p$b" <=? V "out_p" + 0 &&? V "out_p" + 0 + 8 <=? V "out_p$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "copy$b" ;;
   "mend"⟦V "$a"⟧ ::= V "copy$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= G "g_src_len" + 0 ;;
   ASSERT (G "g_src_len$b" <=? G "g_src_len" + 0 &&? G "g_src_len" + 0 + 8 <=? G "g_src_len$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= V "k" ;;
   "$a" ::= V "out_n" + 0 ;;
   ASSERT (V "out_n$b" <=? V "out_n" + 0 &&? V "out_n" + 0 + 8 <=? V "out_n$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_unwrap_text" ::= 0 ;;
  RET

def read_extraBody : Cmd :=
  "ext_len" ::= 0 ;;
  "ext_off" ::= 0 ;;
  WHEN (V "size" >=? 48) (
    CALL "get_u16" [V "buffer" + 40, V "buffer$b", V "buffer$e"] ;;
    "ext_len" ::= G "ret_get_u16" ;;
    CALL "get_u32" [V "buffer" + 44, V "buffer$b", V "buffer$e"] ;;
    "ext_off" ::= G "ret_get_u32" ;;
    WHEN (V "ext_len" >? 0) (
      WHEN (V "size" <=? V "ext_off" ||? V "size" <? BV.add 32 (V "ext_off") (V "ext_len") ||? V "ext_off" <? 48) (
        G "ret_read_extra" ::= 61 ;;
        RET) ;;
      CALL "malloc" [V "ext_len"] ;;
      ("$v" ::= G "ret_malloc" ;;
       "$a" ::= V "ctx" + 16 ;;
       ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
       "mbase"⟦V "$a"⟧ ::= G "ret_malloc$b" ;;
       "mend"⟦V "$a"⟧ ::= G "ret_malloc$e" ;;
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
        RET) ;;
      ("$a" ::= V "ctx" + 16 ;;
       ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
       "t" ::= A "mem" (V "$a") ;;
       "t$b" ::= A "mbase" (V "$a") ;;
       "t$e" ::= A "mend" (V "$a")) ;;
      CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "buffer" + V "ext_off", V "buffer$b", V "buffer$e", V "ext_len"])) ;;
  ("$v" ::= V "ext_len" ;;
   "$a" ::= V "ctx" + 24 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 24 &&? V "ctx" + 24 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_read_extra" ::= 0 ;;
  RET

def read_replyBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("result" ::= 0 ;;
   CALL "alloca" [8] ;;
   ("msg_slot" ::= G "ret_alloca" + 0 ;;
    "msg_slot$b" ::= G "ret_alloca$b" ;;
    "msg_slot$e" ::= G "ret_alloca$e") ;;
   ("nul" ::= 0 ;;
    "nul$b" ::= 0 ;;
    "nul$e" ::= 0) ;;
   ("$v" ::= V "nul" ;;
    "$a" ::= V "msg_slot" + 0 ;;
    ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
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
   CALL "alloca" [8] ;;
   ("len_slot" ::= G "ret_alloca" + 0 ;;
    "len_slot$b" ::= G "ret_alloca$b" ;;
    "len_slot$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "len_slot" + 0 ;;
    ASSERT (V "len_slot$b" <=? V "len_slot" + 0 &&? V "len_slot" + 0 + 8 <=? V "len_slot$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "strlen" [V "text" + 0, V "text$b", V "text$e"] ;;
   WHEN (G "ret_strlen" !=? 0) (
     ("$a" ::= V "text" + 0 ;;
      ASSERT (V "text$b" <=? V "text" + 0 &&? V "text" + 0 + 1 <=? V "text$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" !=? 61) (
       CALL "unwrap_text" [V "text" + 0, V "text$b", V "text$e", V "msg_slot" + 0, V "msg_slot$b", V "msg_slot$e", V "len_slot" + 0, V "len_slot$b", V "len_slot$e"] ;;
       "result" ::= G "ret_unwrap_text" ;;
       WHEN (V "result" !=? 0) (
         G "ret_read_reply" ::= V "result" ;;
         G "stk_top" ::= V "$sp" ;;
         RET))) ;;
   ("$a" ::= V "msg_slot" + 0 ;;
    ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
    "t" ::= A "mem" (V "$a") ;;
    "t$b" ::= A "mbase" (V "$a") ;;
    "t$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "t" ==? 0) (
     G "ret_read_reply" ::= 61 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "ctx" + 0 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 4 <=? V "ctx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$a" ::= V "len_slot" + 0 ;;
    ASSERT (V "len_slot$b" <=? V "len_slot" + 0 &&? V "len_slot" + 0 + 8 <=? V "len_slot$e") ;;
    "tl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "tl" <? 32) (
     ("$a" ::= V "msg_slot" + 0 ;;
      ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     CALL "free" [V "t" + 0, V "t$b", V "t$e"] ;;
     G "ret_read_reply" ::= 61 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "msg_slot" + 0 ;;
    ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
    "t" ::= A "mem" (V "$a") ;;
    "t$b" ::= A "mbase" (V "$a") ;;
    "t$e" ::= A "mend" (V "$a")) ;;
   CALL "memcmp" [V "t" + 0, V "t$b", V "t$e", G "g_sig" + 0, G "g_sig$b", G "g_sig$e", 8] ;;
   WHEN (G "ret_memcmp" !=? 0) (
     ("$a" ::= V "msg_slot" + 0 ;;
      ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     CALL "free" [V "t" + 0, V "t$b", V "t$e"] ;;
     G "ret_read_reply" ::= 61 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "msg_slot" + 0 ;;
    ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
    "t" ::= A "mem" (V "$a") ;;
    "t$b" ::= A "mbase" (V "$a") ;;
    "t$e" ::= A "mend" (V "$a")) ;;
   CALL "memcmp" [V "t" + 8, V "t$b", V "t$e", G "g_kind" + 0, G "g_kind$b", G "g_kind$e", 4] ;;
   WHEN (G "ret_memcmp" !=? 0) (
     ("$a" ::= V "msg_slot" + 0 ;;
      ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     CALL "free" [V "t" + 0, V "t$b", V "t$e"] ;;
     G "ret_read_reply" ::= 61 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "msg_slot" + 0 ;;
    ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
    "t" ::= A "mem" (V "$a") ;;
    "t$b" ::= A "mbase" (V "$a") ;;
    "t$e" ::= A "mend" (V "$a")) ;;
   CALL "get_u32" [V "t" + 20, V "t$b", V "t$e"] ;;
   ("$v" ::= G "ret_get_u32" ;;
    "$a" ::= V "ctx" + 0 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 4 <=? V "ctx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$a" ::= V "msg_slot" + 0 ;;
    ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
    "t" ::= A "mem" (V "$a") ;;
    "t$b" ::= A "mbase" (V "$a") ;;
    "t$e" ::= A "mend" (V "$a")) ;;
   CALL "memcpy" [V "ctx" + 4, V "ctx$b", V "ctx$e", V "t" + 24, V "t$b", V "t$e", 8] ;;
   ("$a" ::= V "ctx" + 0 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 4 <=? V "ctx$e") ;;
    "fl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (BV.band 32 (V "fl") 8388608 !=? 0) (
     ("$a" ::= V "msg_slot" + 0 ;;
      ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
      "t" ::= A "mem" (V "$a") ;;
      "t$b" ::= A "mbase" (V "$a") ;;
      "t$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "len_slot" + 0 ;;
      ASSERT (V "len_slot$b" <=? V "len_slot" + 0 &&? V "len_slot" + 0 + 8 <=? V "len_slot$e") ;;
      "tl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     CALL "read_extra" [V "data" + 0, V "data$b", V "data$e", V "t" + 0, V "t$b", V "t$e", V "tl", V "ctx" + 0, V "ctx$b", V "ctx$e"] ;;
     "result" ::= G "ret_read_extra" ;;
     WHEN (V "result" !=? 0) (
       ("$a" ::= V "msg_slot" + 0 ;;
        ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
        "t" ::= A "mem" (V "$a") ;;
        "t$b" ::= A "mbase" (V "$a") ;;
        "t$e" ::= A "mend" (V "$a")) ;;
       CALL "free" [V "t" + 0, V "t$b", V "t$e"] ;;
       G "ret_read_reply" ::= V "result" ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   ("$a" ::= V "msg_slot" + 0 ;;
    ASSERT (V "msg_slot$b" <=? V "msg_slot" + 0 &&? V "msg_slot" + 0 + 8 <=? V "msg_slot$e") ;;
    "t" ::= A "mem" (V "$a") ;;
    "t$b" ::= A "mbase" (V "$a") ;;
    "t$e" ::= A "mend" (V "$a")) ;;
   CALL "free" [V "t" + 0, V "t$b", V "t$e"] ;;
   G "ret_read_reply" ::= V "result" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- A decoder of a binary reply message given as a text argument: an unwrapping
step turns the argument into a heap copy of the message (here: a copy of the
input, which a global holds), then the decoder checks the size, an 8-byte
signature and a 4-byte kind, reads a flag word and an 8-byte key into a
context record, and, when a flag bit announces it, copies an extra block
given by a 16-bit length and a 32-bit offset. `offset + length` is computed
in 32 bits (it wraps) before the comparison with the 64-bit message size.
The message pointer and its length have their address taken, so they are
8-byte stack objects (`msg_slot`, `len_slot`) and every read of them is a
checked load. Diagnostics are no-ops.

Layout (LP64): context, 32 bytes: flags 0, key 4 (8 bytes), extra block
pointer 16, extra length 24 (32-bit). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_get_u16" : GVar), ("ret_get_u32" : GVar), ("ret_unwrap_text" : GVar), ("ret_read_extra" : GVar), ("ret_read_reply" : GVar), ("g_sig" : GVar), ("g_sig$b" : GVar), ("g_sig$e" : GVar), ("g_kind" : GVar), ("g_kind$b" : GVar), ("g_kind$e" : GVar), ("g_src" : GVar), ("g_src$b" : GVar), ("g_src$e" : GVar), ("g_src_len" : GVar), ("g_src_len$b" : GVar), ("g_src_len$e" : GVar), ("h_msg" : GVar), ("h_msg$b" : GVar), ("h_msg$e" : GVar), ("h_ctx" : GVar), ("h_ctx$b" : GVar), ("h_ctx$e" : GVar)]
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
    (("get_u16", proc ["buf", "buf$b", "buf$e"] ["b0", "b1", "$a", "$v"] get_u16Body) : PName × Proc),
    (("get_u32", proc ["buf", "buf$b", "buf$e"] ["b0", "b1", "b2", "b3", "$a", "$v"] get_u32Body) : PName × Proc),
    (("unwrap_text", proc ["src", "src$b", "src$e", "out_p", "out_p$b", "out_p$e", "out_n", "out_n$b", "out_n$e"] ["nul", "nul$b", "nul$e", "copy", "copy$b", "copy$e", "s", "s$b", "s$e", "k", "$a", "$v"] unwrap_textBody) : PName × Proc),
    (("read_extra", proc ["data", "data$b", "data$e", "buffer", "buffer$b", "buffer$e", "size", "ctx", "ctx$b", "ctx$e"] ["t", "t$b", "t$e", "ext_len", "ext_off", "$a", "$v"] read_extraBody) : PName × Proc),
    (("read_reply", proc ["data", "data$b", "data$e", "text", "text$b", "text$e", "ctx", "ctx$b", "ctx$e"] [("msg_slot" : Var), ("msg_slot$b" : Var), ("msg_slot$e" : Var), ("len_slot" : Var), ("len_slot$b" : Var), ("len_slot$e" : Var), ("nul" : Var), ("nul$b" : Var), ("nul$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("result" : Var), ("c" : Var), ("tl" : Var), ("fl" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] read_replyBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T023
