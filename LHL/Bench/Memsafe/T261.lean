/-
  memsafe benchmark `memsafe_261`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T261Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T261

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
  ((G "$in" ::= 1 ;;
    G "$in$b" ::= 1 ;;
    G "$in$e" ::= 1 + G "$n" ;;
    G "heap_top" ::= (1 + G "$n" + 16) / 16 * 16 ;;
    G "stk_top" ::= G "mem_cap") ;;
   CALL "malloc" [24] ;;
   (G "h_mb" ::= G "ret_malloc" + 0 ;;
    G "h_mb$b" ::= G "ret_malloc$b" ;;
    G "h_mb$e" ::= G "ret_malloc$e") ;;
   CALL "malloc" [40] ;;
   (G "h_ctx" ::= G "ret_malloc" + 0 ;;
    G "h_ctx$b" ::= G "ret_malloc$b" ;;
    G "h_ctx$e" ::= G "ret_malloc$e") ;;
   (G "h_rd" ::= 1 ;;
    G "h_rd$b" ::= 0 ;;
    G "h_rd$e" ::= 0) ;;
   (G "h_sk" ::= 2 ;;
    G "h_sk$b" ::= 0 ;;
    G "h_sk$e" ::= 0) ;;
   G "h_wr" ::= 3 ;;
   G "h_wr$b" ::= 0 ;;
   G "h_wr$e" ::= 0) ;;
  CALL "calloc" [1, 8] ;;
  (G "h_d" ::= G "ret_calloc" + 0 ;;
   G "h_d$b" ::= G "ret_calloc$b" ;;
   G "h_d$e" ::= G "ret_calloc$e") ;;
  ((G "h_p" ::= G "$in" + 0 ;;
    G "h_p$b" ::= G "$in$b" ;;
    G "h_p$e" ::= G "$in$e") ;;
   ("$v" ::= G "h_p" ;;
    "$a" ::= G "h_mb" + 0 ;;
    ASSERT (G "h_mb$b" <=? G "h_mb" + 0 &&? G "h_mb" + 0 + 8 <=? G "h_mb$e") ;;
    "mbase"⟦V "$a"⟧ ::= G "h_p$b" ;;
    "mend"⟦V "$a"⟧ ::= G "h_p$e" ;;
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
    "$a" ::= G "h_mb" + 8 ;;
    ASSERT (G "h_mb$b" <=? G "h_mb" + 8 &&? G "h_mb" + 8 + 8 <=? G "h_mb$e") ;;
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
    "$a" ::= G "h_mb" + 16 ;;
    ASSERT (G "h_mb$b" <=? G "h_mb" + 16 &&? G "h_mb" + 16 + 8 <=? G "h_mb$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "ctx_setup" [G "h_ctx" + 0, G "h_ctx$b", G "h_ctx$e", G "h_mb" + 0, G "h_mb$b", G "h_mb$e", G "h_rd" + 0, G "h_rd$b", G "h_rd$e", G "h_sk" + 0, G "h_sk$b", G "h_sk$e", G "h_wr" + 0, G "h_wr$b", G "h_wr$e"]) ;;
  CALL "get_int" [G "h_ctx" + 0, G "h_ctx$b", G "h_ctx$e", G "h_d" + 0, G "h_d$b", G "h_d$e"] ;;
  G "h_r" ::= G "ret_get_int"

def host_orderBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("one" ::= G "ret_alloca" + 0 ;;
    "one$b" ::= G "ret_alloca$b" ;;
    "one$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 1 ;;
    "$a" ::= V "one" + 0 ;;
    ASSERT (V "one$b" <=? V "one" + 0 &&? V "one" + 0 + 4 <=? V "one$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   (("$a" ::= V "one" + 0 ;;
     ASSERT (V "one$b" <=? V "one" + 0 &&? V "one" + 0 + 1 <=? V "one$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
   IF (V "c" ==? 0) (
     G "ret_host_order" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     G "ret_host_order" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
  G "stk_top" ::= V "$sp"

def swap16Body : Cmd :=
  CALL "host_order" [] ;;
  WHEN (G "ret_host_order" ==? 0) (
    G "ret_swap16" ::= BV.cast 16 (BV.bor 32 (BV.band 32 (BV.lshr 32 (V "x") 8) 255) (BV.band 32 (BV.shl 32 (V "x") 8) 65280)) ;;
    RET) ;;
  G "ret_swap16" ::= V "x" ;;
  RET

def swap32Body : Cmd :=
  CALL "host_order" [] ;;
  WHEN (G "ret_host_order" ==? 0) (
    CALL "swap16" [BV.cast 16 (BV.lshr 32 (V "x") 16)] ;;
    "hi" ::= G "ret_swap16" ;;
    CALL "swap16" [BV.cast 16 (BV.band 32 (V "x") 65535)] ;;
    "lo" ::= G "ret_swap16" ;;
    G "ret_swap32" ::= BV.bor 32 (V "hi") (BV.shl 32 (V "lo") 16) ;;
    RET) ;;
  G "ret_swap32" ::= V "x" ;;
  RET

def ctx_setupBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= V "stream" ;;
   "$a" ::= V "ctx" + 8 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "stream$b" ;;
   "mend"⟦V "$a"⟧ ::= V "stream$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "rd" ;;
   "$a" ::= V "ctx" + 16 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "rd$b" ;;
   "mend"⟦V "$a"⟧ ::= V "rd$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "sk" ;;
   "$a" ::= V "ctx" + 24 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 24 &&? V "ctx" + 24 + 8 <=? V "ctx$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "sk$b" ;;
   "mend"⟦V "$a"⟧ ::= V "sk$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  "$v" ::= V "wr" ;;
  "$a" ::= V "ctx" + 32 ;;
  ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 8 <=? V "ctx$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "wr$b" ;;
  "mend"⟦V "$a"⟧ ::= V "wr$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def src_readBody : Cmd :=
  ("$a" ::= V "ctx" + 8 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 8 &&? V "ctx" + 8 + 8 <=? V "ctx$e") ;;
   "b" ::= A "mem" (V "$a") ;;
   "b$b" ::= A "mbase" (V "$a") ;;
   "b$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 8 <=? V "b$e") ;;
   "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "ps" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (BV.sub 64 (V "sz") (V "ps") <? V "limit") (
    G "ret_src_read" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "ps" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "memcpy" [V "dst" + 0, V "dst$b", V "dst$e", V "d" + V "ps", V "d$b", V "d$e", V "limit"] ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "ps" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "ps") (V "limit") ;;
   "$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_src_read" ::= 1 ;;
  RET

def get_byteBody : Cmd :=
  (("$a" ::= V "ctx" + 16 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
    "fn" ::= A "mem" (V "$a") ;;
    "fn$b" ::= A "mbase" (V "$a") ;;
    "fn$e" ::= A "mend" (V "$a")) ;;
   IF (V "fn" ==? 1) (
     CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "x" + 0, V "x$b", V "x$e", 1] ;;
     "ok" ::= G "ret_src_read") (
     STOP)) ;;
  G "ret_get_byte" ::= V "ok" ;;
  RET

def get_tagBody : Cmd :=
  CALL "get_byte" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "tag" + 0, V "tag$b", V "tag$e"] ;;
  WHEN (G "ret_get_byte" !=? 0) (
    G "ret_get_tag" ::= 1 ;;
    RET) ;;
  ("$v" ::= 7 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_get_tag" ::= 0 ;;
  RET

def tag_kindBody : Cmd :=
  WHEN (V "t" <=? 127) (
    ("$v" ::= 0 ;;
     "$a" ::= V "kind" + 0 ;;
     ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_tag_kind" ::= 1 ;;
    RET) ;;
  WHEN (V "t" <=? 143) (
    ("$v" ::= 1 ;;
     "$a" ::= V "kind" + 0 ;;
     ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_tag_kind" ::= 1 ;;
    RET) ;;
  WHEN (V "t" <=? 159) (
    ("$v" ::= 2 ;;
     "$a" ::= V "kind" + 0 ;;
     ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_tag_kind" ::= 1 ;;
    RET) ;;
  WHEN (V "t" <=? 191) (
    ("$v" ::= 3 ;;
     "$a" ::= V "kind" + 0 ;;
     ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_tag_kind" ::= 1 ;;
    RET) ;;
  WHEN (V "t" >=? 224) (
    ("$v" ::= 34 ;;
     "$a" ::= V "kind" + 0 ;;
     ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_tag_kind" ::= 1 ;;
    RET) ;;
  IF (V "t" ==? 192) (
    ("$v" ::= 4 ;;
     "$a" ::= V "kind" + 0 ;;
     ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_tag_kind" ::= 1 ;;
    RET) (
    IF (V "t" ==? 194) (
      ("$v" ::= 5 ;;
       "$a" ::= V "kind" + 0 ;;
       ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_tag_kind" ::= 1 ;;
      RET) (
      IF (V "t" ==? 195) (
        ("$v" ::= 5 ;;
         "$a" ::= V "kind" + 0 ;;
         ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        G "ret_tag_kind" ::= 1 ;;
        RET) (
        IF (V "t" ==? 196) (
          ("$v" ::= 6 ;;
           "$a" ::= V "kind" + 0 ;;
           ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          G "ret_tag_kind" ::= 1 ;;
          RET) (
          IF (V "t" ==? 197) (
            ("$v" ::= 7 ;;
             "$a" ::= V "kind" + 0 ;;
             ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            G "ret_tag_kind" ::= 1 ;;
            RET) (
            IF (V "t" ==? 198) (
              ("$v" ::= 8 ;;
               "$a" ::= V "kind" + 0 ;;
               ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              G "ret_tag_kind" ::= 1 ;;
              RET) (
              IF (V "t" ==? 199) (
                ("$v" ::= 9 ;;
                 "$a" ::= V "kind" + 0 ;;
                 ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) ;;
                G "ret_tag_kind" ::= 1 ;;
                RET) (
                IF (V "t" ==? 200) (
                  ("$v" ::= 10 ;;
                   "$a" ::= V "kind" + 0 ;;
                   ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) ;;
                  G "ret_tag_kind" ::= 1 ;;
                  RET) (
                  IF (V "t" ==? 201) (
                    ("$v" ::= 11 ;;
                     "$a" ::= V "kind" + 0 ;;
                     ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                     SKIP) ;;
                    G "ret_tag_kind" ::= 1 ;;
                    RET) (
                    IF (V "t" ==? 202) (
                      ("$v" ::= 12 ;;
                       "$a" ::= V "kind" + 0 ;;
                       ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       SKIP) ;;
                      G "ret_tag_kind" ::= 1 ;;
                      RET) (
                      IF (V "t" ==? 203) (
                        ("$v" ::= 13 ;;
                         "$a" ::= V "kind" + 0 ;;
                         ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                         SKIP) ;;
                        G "ret_tag_kind" ::= 1 ;;
                        RET) (
                        IF (V "t" ==? 204) (
                          ("$v" ::= 14 ;;
                           "$a" ::= V "kind" + 0 ;;
                           ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                           SKIP) ;;
                          G "ret_tag_kind" ::= 1 ;;
                          RET) (
                          IF (V "t" ==? 205) (
                            ("$v" ::= 15 ;;
                             "$a" ::= V "kind" + 0 ;;
                             ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                             SKIP) ;;
                            G "ret_tag_kind" ::= 1 ;;
                            RET) (
                            IF (V "t" ==? 206) (
                              ("$v" ::= 16 ;;
                               "$a" ::= V "kind" + 0 ;;
                               ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                               SKIP) ;;
                              G "ret_tag_kind" ::= 1 ;;
                              RET) (
                              IF (V "t" ==? 207) (
                                ("$v" ::= 17 ;;
                                 "$a" ::= V "kind" + 0 ;;
                                 ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                 SKIP) ;;
                                G "ret_tag_kind" ::= 1 ;;
                                RET) (
                                IF (V "t" ==? 208) (
                                  ("$v" ::= 18 ;;
                                   "$a" ::= V "kind" + 0 ;;
                                   ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                   SKIP) ;;
                                  G "ret_tag_kind" ::= 1 ;;
                                  RET) (
                                  IF (V "t" ==? 209) (
                                    ("$v" ::= 19 ;;
                                     "$a" ::= V "kind" + 0 ;;
                                     ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                     SKIP) ;;
                                    G "ret_tag_kind" ::= 1 ;;
                                    RET) (
                                    IF (V "t" ==? 210) (
                                      ("$v" ::= 20 ;;
                                       "$a" ::= V "kind" + 0 ;;
                                       ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                       SKIP) ;;
                                      G "ret_tag_kind" ::= 1 ;;
                                      RET) (
                                      IF (V "t" ==? 211) (
                                        ("$v" ::= 21 ;;
                                         "$a" ::= V "kind" + 0 ;;
                                         ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                         SKIP) ;;
                                        G "ret_tag_kind" ::= 1 ;;
                                        RET) (
                                        IF (V "t" ==? 212) (
                                          ("$v" ::= 22 ;;
                                           "$a" ::= V "kind" + 0 ;;
                                           ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                           SKIP) ;;
                                          G "ret_tag_kind" ::= 1 ;;
                                          RET) (
                                          IF (V "t" ==? 213) (
                                            ("$v" ::= 23 ;;
                                             "$a" ::= V "kind" + 0 ;;
                                             ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                             SKIP) ;;
                                            G "ret_tag_kind" ::= 1 ;;
                                            RET) (
                                            IF (V "t" ==? 214) (
                                              ("$v" ::= 24 ;;
                                               "$a" ::= V "kind" + 0 ;;
                                               ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                               SKIP) ;;
                                              G "ret_tag_kind" ::= 1 ;;
                                              RET) (
                                              IF (V "t" ==? 215) (
                                                ("$v" ::= 25 ;;
                                                 "$a" ::= V "kind" + 0 ;;
                                                 ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                 SKIP) ;;
                                                G "ret_tag_kind" ::= 1 ;;
                                                RET) (
                                                IF (V "t" ==? 216) (
                                                  ("$v" ::= 26 ;;
                                                   "$a" ::= V "kind" + 0 ;;
                                                   ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                   SKIP) ;;
                                                  G "ret_tag_kind" ::= 1 ;;
                                                  RET) (
                                                  IF (V "t" ==? 217) (
                                                    ("$v" ::= 27 ;;
                                                     "$a" ::= V "kind" + 0 ;;
                                                     ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                     SKIP) ;;
                                                    G "ret_tag_kind" ::= 1 ;;
                                                    RET) (
                                                    IF (V "t" ==? 218) (
                                                      ("$v" ::= 28 ;;
                                                       "$a" ::= V "kind" + 0 ;;
                                                       ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                       SKIP) ;;
                                                      G "ret_tag_kind" ::= 1 ;;
                                                      RET) (
                                                      IF (V "t" ==? 219) (
                                                        ("$v" ::= 29 ;;
                                                         "$a" ::= V "kind" + 0 ;;
                                                         ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                                         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                         SKIP) ;;
                                                        G "ret_tag_kind" ::= 1 ;;
                                                        RET) (
                                                        IF (V "t" ==? 220) (
                                                          ("$v" ::= 30 ;;
                                                           "$a" ::= V "kind" + 0 ;;
                                                           ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                                           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                           SKIP) ;;
                                                          G "ret_tag_kind" ::= 1 ;;
                                                          RET) (
                                                          IF (V "t" ==? 221) (
                                                            ("$v" ::= 31 ;;
                                                             "$a" ::= V "kind" + 0 ;;
                                                             ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                                             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                             SKIP) ;;
                                                            G "ret_tag_kind" ::= 1 ;;
                                                            RET) (
                                                            IF (V "t" ==? 222) (
                                                              ("$v" ::= 32 ;;
                                                               "$a" ::= V "kind" + 0 ;;
                                                               ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                                               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                               SKIP) ;;
                                                              G "ret_tag_kind" ::= 1 ;;
                                                              RET) (
                                                              IF (V "t" ==? 223) (
                                                                ("$v" ::= 33 ;;
                                                                 "$a" ::= V "kind" + 0 ;;
                                                                 ASSERT (V "kind$b" <=? V "kind" + 0 &&? V "kind" + 0 + 1 <=? V "kind$e") ;;
                                                                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                 SKIP) ;;
                                                                G "ret_tag_kind" ::= 1 ;;
                                                                RET) (
                                                                G "ret_tag_kind" ::= 0 ;;
                                                                RET)))))))))))))))))))))))))))))))

def get_lenBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("t1" ::= G "ret_alloca" + 0 ;;
    "t1$b" ::= G "ret_alloca$b" ;;
    "t1$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "t1" + 0 ;;
    ASSERT (V "t1$b" <=? V "t1" + 0 &&? V "t1" + 0 + 1 <=? V "t1$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "alloca" [2] ;;
   ("t2" ::= G "ret_alloca" + 0 ;;
    "t2$b" ::= G "ret_alloca$b" ;;
    "t2$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "t2" + 0 ;;
    ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 2 <=? V "t2$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   CALL "alloca" [4] ;;
   ("t4" ::= G "ret_alloca" + 0 ;;
    "t4$b" ::= G "ret_alloca$b" ;;
    "t4$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "t4" + 0 ;;
    ASSERT (V "t4$b" <=? V "t4" + 0 &&? V "t4" + 0 + 4 <=? V "t4$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   IF (V "kind" ==? 0) (
     ("$v" ::= 0 ;;
      "$a" ::= V "size" + 0 ;;
      ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     G "ret_get_len" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     IF (V "kind" ==? 1) (
       ("$v" ::= BV.band 32 (V "t") 15 ;;
        "$a" ::= V "size" + 0 ;;
        ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       G "ret_get_len" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       IF (V "kind" ==? 2) (
         ("$v" ::= BV.band 32 (V "t") 15 ;;
          "$a" ::= V "size" + 0 ;;
          ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
         G "ret_get_len" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) (
         IF (V "kind" ==? 3) (
           ("$v" ::= BV.band 32 (V "t") 31 ;;
            "$a" ::= V "size" + 0 ;;
            ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            SKIP) ;;
           G "ret_get_len" ::= 1 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) (
           IF (V "kind" ==? 4) (
             ("$v" ::= 0 ;;
              "$a" ::= V "size" + 0 ;;
              ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              SKIP) ;;
             G "ret_get_len" ::= 1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) (
             IF (V "kind" ==? 5) (
               ("$v" ::= 0 ;;
                "$a" ::= V "size" + 0 ;;
                ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                SKIP) ;;
               G "ret_get_len" ::= 1 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) (
               IF (V "kind" ==? 6) (
                 (("$a" ::= V "ctx" + 16 ;;
                   ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                   "fn" ::= A "mem" (V "$a") ;;
                   "fn$b" ::= A "mbase" (V "$a") ;;
                   "fn$e" ::= A "mend" (V "$a")) ;;
                  IF (V "fn" ==? 1) (
                    CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t1" + 0, V "t1$b", V "t1$e", 1] ;;
                    "ok" ::= G "ret_src_read") (
                    STOP)) ;;
                 WHEN (V "ok" ==? 0) (
                   ("$v" ::= 14 ;;
                    "$a" ::= V "ctx" + 0 ;;
                    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    SKIP) ;;
                   G "ret_get_len" ::= 0 ;;
                   G "stk_top" ::= V "$sp" ;;
                   RET) ;;
                 ("$a" ::= V "t1" + 0 ;;
                  ASSERT (V "t1$b" <=? V "t1" + 0 &&? V "t1" + 0 + 1 <=? V "t1$e") ;;
                  "v" ::= A "mem" (V "$a") + 256 * 0) ;;
                 SKIP ;;
                 ("$v" ::= V "v" ;;
                  "$a" ::= V "size" + 0 ;;
                  ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  SKIP) ;;
                 G "ret_get_len" ::= 1 ;;
                 G "stk_top" ::= V "$sp" ;;
                 RET) (
                 IF (V "kind" ==? 7) (
                   (("$a" ::= V "ctx" + 16 ;;
                     ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                     "fn" ::= A "mem" (V "$a") ;;
                     "fn$b" ::= A "mbase" (V "$a") ;;
                     "fn$e" ::= A "mend" (V "$a")) ;;
                    IF (V "fn" ==? 1) (
                      CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t2" + 0, V "t2$b", V "t2$e", 2] ;;
                      "ok" ::= G "ret_src_read") (
                      STOP)) ;;
                   WHEN (V "ok" ==? 0) (
                     ("$v" ::= 14 ;;
                      "$a" ::= V "ctx" + 0 ;;
                      ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                      SKIP) ;;
                     G "ret_get_len" ::= 0 ;;
                     G "stk_top" ::= V "$sp" ;;
                     RET) ;;
                   ("$a" ::= V "t2" + 0 ;;
                    ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 2 <=? V "t2$e") ;;
                    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                   (CALL "swap16" [V "v"] ;;
                    "v" ::= G "ret_swap16") ;;
                   ("$v" ::= V "v" ;;
                    "$a" ::= V "size" + 0 ;;
                    ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    SKIP) ;;
                   G "ret_get_len" ::= 1 ;;
                   G "stk_top" ::= V "$sp" ;;
                   RET) (
                   IF (V "kind" ==? 8) (
                     (("$a" ::= V "ctx" + 16 ;;
                       ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                       "fn" ::= A "mem" (V "$a") ;;
                       "fn$b" ::= A "mbase" (V "$a") ;;
                       "fn$e" ::= A "mend" (V "$a")) ;;
                      IF (V "fn" ==? 1) (
                        CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t4" + 0, V "t4$b", V "t4$e", 4] ;;
                        "ok" ::= G "ret_src_read") (
                        STOP)) ;;
                     WHEN (V "ok" ==? 0) (
                       ("$v" ::= 14 ;;
                        "$a" ::= V "ctx" + 0 ;;
                        ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                        SKIP) ;;
                       G "ret_get_len" ::= 0 ;;
                       G "stk_top" ::= V "$sp" ;;
                       RET) ;;
                     ("$a" ::= V "t4" + 0 ;;
                      ASSERT (V "t4$b" <=? V "t4" + 0 &&? V "t4" + 0 + 4 <=? V "t4$e") ;;
                      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     (CALL "swap32" [V "v"] ;;
                      "v" ::= G "ret_swap32") ;;
                     ("$v" ::= V "v" ;;
                      "$a" ::= V "size" + 0 ;;
                      ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                      SKIP) ;;
                     G "ret_get_len" ::= 1 ;;
                     G "stk_top" ::= V "$sp" ;;
                     RET) (
                     IF (V "kind" ==? 9) (
                       (("$a" ::= V "ctx" + 16 ;;
                         ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                         "fn" ::= A "mem" (V "$a") ;;
                         "fn$b" ::= A "mbase" (V "$a") ;;
                         "fn$e" ::= A "mend" (V "$a")) ;;
                        IF (V "fn" ==? 1) (
                          CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t1" + 0, V "t1$b", V "t1$e", 1] ;;
                          "ok" ::= G "ret_src_read") (
                          STOP)) ;;
                       WHEN (V "ok" ==? 0) (
                         ("$v" ::= 14 ;;
                          "$a" ::= V "ctx" + 0 ;;
                          ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                          SKIP) ;;
                         G "ret_get_len" ::= 0 ;;
                         G "stk_top" ::= V "$sp" ;;
                         RET) ;;
                       ("$a" ::= V "t1" + 0 ;;
                        ASSERT (V "t1$b" <=? V "t1" + 0 &&? V "t1" + 0 + 1 <=? V "t1$e") ;;
                        "v" ::= A "mem" (V "$a") + 256 * 0) ;;
                       SKIP ;;
                       ("$v" ::= V "v" ;;
                        "$a" ::= V "size" + 0 ;;
                        ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                        SKIP) ;;
                       G "ret_get_len" ::= 1 ;;
                       G "stk_top" ::= V "$sp" ;;
                       RET) (
                       IF (V "kind" ==? 10) (
                         (("$a" ::= V "ctx" + 16 ;;
                           ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                           "fn" ::= A "mem" (V "$a") ;;
                           "fn$b" ::= A "mbase" (V "$a") ;;
                           "fn$e" ::= A "mend" (V "$a")) ;;
                          IF (V "fn" ==? 1) (
                            CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t2" + 0, V "t2$b", V "t2$e", 2] ;;
                            "ok" ::= G "ret_src_read") (
                            STOP)) ;;
                         WHEN (V "ok" ==? 0) (
                           ("$v" ::= 14 ;;
                            "$a" ::= V "ctx" + 0 ;;
                            ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                            SKIP) ;;
                           G "ret_get_len" ::= 0 ;;
                           G "stk_top" ::= V "$sp" ;;
                           RET) ;;
                         ("$a" ::= V "t2" + 0 ;;
                          ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 2 <=? V "t2$e") ;;
                          "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                         (CALL "swap16" [V "v"] ;;
                          "v" ::= G "ret_swap16") ;;
                         ("$v" ::= V "v" ;;
                          "$a" ::= V "size" + 0 ;;
                          ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                          SKIP) ;;
                         G "ret_get_len" ::= 1 ;;
                         G "stk_top" ::= V "$sp" ;;
                         RET) (
                         IF (V "kind" ==? 11) (
                           (("$a" ::= V "ctx" + 16 ;;
                             ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                             "fn" ::= A "mem" (V "$a") ;;
                             "fn$b" ::= A "mbase" (V "$a") ;;
                             "fn$e" ::= A "mend" (V "$a")) ;;
                            IF (V "fn" ==? 1) (
                              CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t4" + 0, V "t4$b", V "t4$e", 4] ;;
                              "ok" ::= G "ret_src_read") (
                              STOP)) ;;
                           WHEN (V "ok" ==? 0) (
                             ("$v" ::= 14 ;;
                              "$a" ::= V "ctx" + 0 ;;
                              ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                              SKIP) ;;
                             G "ret_get_len" ::= 0 ;;
                             G "stk_top" ::= V "$sp" ;;
                             RET) ;;
                           ("$a" ::= V "t4" + 0 ;;
                            ASSERT (V "t4$b" <=? V "t4" + 0 &&? V "t4" + 0 + 4 <=? V "t4$e") ;;
                            "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                           (CALL "swap32" [V "v"] ;;
                            "v" ::= G "ret_swap32") ;;
                           ("$v" ::= V "v" ;;
                            "$a" ::= V "size" + 0 ;;
                            ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                            SKIP) ;;
                           G "ret_get_len" ::= 1 ;;
                           G "stk_top" ::= V "$sp" ;;
                           RET) (
                           IF (V "kind" ==? 12) (
                             ("$v" ::= 4 ;;
                              "$a" ::= V "size" + 0 ;;
                              ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                              SKIP) ;;
                             G "ret_get_len" ::= 1 ;;
                             G "stk_top" ::= V "$sp" ;;
                             RET) (
                             IF (V "kind" ==? 13) (
                               ("$v" ::= 8 ;;
                                "$a" ::= V "size" + 0 ;;
                                ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                SKIP) ;;
                               G "ret_get_len" ::= 1 ;;
                               G "stk_top" ::= V "$sp" ;;
                               RET) (
                               IF (V "kind" ==? 14) (
                                 ("$v" ::= 1 ;;
                                  "$a" ::= V "size" + 0 ;;
                                  ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                  SKIP) ;;
                                 G "ret_get_len" ::= 1 ;;
                                 G "stk_top" ::= V "$sp" ;;
                                 RET) (
                                 IF (V "kind" ==? 15) (
                                   ("$v" ::= 2 ;;
                                    "$a" ::= V "size" + 0 ;;
                                    ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                    SKIP) ;;
                                   G "ret_get_len" ::= 1 ;;
                                   G "stk_top" ::= V "$sp" ;;
                                   RET) (
                                   IF (V "kind" ==? 16) (
                                     ("$v" ::= 4 ;;
                                      "$a" ::= V "size" + 0 ;;
                                      ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                      SKIP) ;;
                                     G "ret_get_len" ::= 1 ;;
                                     G "stk_top" ::= V "$sp" ;;
                                     RET) (
                                     IF (V "kind" ==? 17) (
                                       ("$v" ::= 8 ;;
                                        "$a" ::= V "size" + 0 ;;
                                        ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                        SKIP) ;;
                                       G "ret_get_len" ::= 1 ;;
                                       G "stk_top" ::= V "$sp" ;;
                                       RET) (
                                       IF (V "kind" ==? 18) (
                                         ("$v" ::= 1 ;;
                                          "$a" ::= V "size" + 0 ;;
                                          ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                          SKIP) ;;
                                         G "ret_get_len" ::= 1 ;;
                                         G "stk_top" ::= V "$sp" ;;
                                         RET) (
                                         IF (V "kind" ==? 19) (
                                           ("$v" ::= 2 ;;
                                            "$a" ::= V "size" + 0 ;;
                                            ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                            SKIP) ;;
                                           G "ret_get_len" ::= 1 ;;
                                           G "stk_top" ::= V "$sp" ;;
                                           RET) (
                                           IF (V "kind" ==? 20) (
                                             ("$v" ::= 4 ;;
                                              "$a" ::= V "size" + 0 ;;
                                              ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                              SKIP) ;;
                                             G "ret_get_len" ::= 1 ;;
                                             G "stk_top" ::= V "$sp" ;;
                                             RET) (
                                             IF (V "kind" ==? 21) (
                                               ("$v" ::= 8 ;;
                                                "$a" ::= V "size" + 0 ;;
                                                ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                SKIP) ;;
                                               G "ret_get_len" ::= 1 ;;
                                               G "stk_top" ::= V "$sp" ;;
                                               RET) (
                                               IF (V "kind" ==? 22) (
                                                 ("$v" ::= 1 ;;
                                                  "$a" ::= V "size" + 0 ;;
                                                  ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                  SKIP) ;;
                                                 G "ret_get_len" ::= 1 ;;
                                                 G "stk_top" ::= V "$sp" ;;
                                                 RET) (
                                                 IF (V "kind" ==? 23) (
                                                   ("$v" ::= 2 ;;
                                                    "$a" ::= V "size" + 0 ;;
                                                    ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                    SKIP) ;;
                                                   G "ret_get_len" ::= 1 ;;
                                                   G "stk_top" ::= V "$sp" ;;
                                                   RET) (
                                                   IF (V "kind" ==? 24) (
                                                     ("$v" ::= 4 ;;
                                                      "$a" ::= V "size" + 0 ;;
                                                      ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                      SKIP) ;;
                                                     G "ret_get_len" ::= 1 ;;
                                                     G "stk_top" ::= V "$sp" ;;
                                                     RET) (
                                                     IF (V "kind" ==? 25) (
                                                       ("$v" ::= 8 ;;
                                                        "$a" ::= V "size" + 0 ;;
                                                        ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                        SKIP) ;;
                                                       G "ret_get_len" ::= 1 ;;
                                                       G "stk_top" ::= V "$sp" ;;
                                                       RET) (
                                                       IF (V "kind" ==? 26) (
                                                         ("$v" ::= 16 ;;
                                                          "$a" ::= V "size" + 0 ;;
                                                          ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                          SKIP) ;;
                                                         G "ret_get_len" ::= 1 ;;
                                                         G "stk_top" ::= V "$sp" ;;
                                                         RET) (
                                                         IF (V "kind" ==? 27) (
                                                           (("$a" ::= V "ctx" + 16 ;;
                                                             ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                             "fn" ::= A "mem" (V "$a") ;;
                                                             "fn$b" ::= A "mbase" (V "$a") ;;
                                                             "fn$e" ::= A "mend" (V "$a")) ;;
                                                            IF (V "fn" ==? 1) (
                                                              CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t1" + 0, V "t1$b", V "t1$e", 1] ;;
                                                              "ok" ::= G "ret_src_read") (
                                                              STOP)) ;;
                                                           WHEN (V "ok" ==? 0) (
                                                             ("$v" ::= 9 ;;
                                                              "$a" ::= V "ctx" + 0 ;;
                                                              ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                              SKIP) ;;
                                                             G "ret_get_len" ::= 0 ;;
                                                             G "stk_top" ::= V "$sp" ;;
                                                             RET) ;;
                                                           ("$a" ::= V "t1" + 0 ;;
                                                            ASSERT (V "t1$b" <=? V "t1" + 0 &&? V "t1" + 0 + 1 <=? V "t1$e") ;;
                                                            "v" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                           SKIP ;;
                                                           ("$v" ::= V "v" ;;
                                                            "$a" ::= V "size" + 0 ;;
                                                            ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                            SKIP) ;;
                                                           G "ret_get_len" ::= 1 ;;
                                                           G "stk_top" ::= V "$sp" ;;
                                                           RET) (
                                                           IF (V "kind" ==? 28) (
                                                             (("$a" ::= V "ctx" + 16 ;;
                                                               ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                               "fn" ::= A "mem" (V "$a") ;;
                                                               "fn$b" ::= A "mbase" (V "$a") ;;
                                                               "fn$e" ::= A "mend" (V "$a")) ;;
                                                              IF (V "fn" ==? 1) (
                                                                CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t2" + 0, V "t2$b", V "t2$e", 2] ;;
                                                                "ok" ::= G "ret_src_read") (
                                                                STOP)) ;;
                                                             WHEN (V "ok" ==? 0) (
                                                               ("$v" ::= 9 ;;
                                                                "$a" ::= V "ctx" + 0 ;;
                                                                ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                SKIP) ;;
                                                               G "ret_get_len" ::= 0 ;;
                                                               G "stk_top" ::= V "$sp" ;;
                                                               RET) ;;
                                                             ("$a" ::= V "t2" + 0 ;;
                                                              ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 2 <=? V "t2$e") ;;
                                                              "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                                                             (CALL "swap16" [V "v"] ;;
                                                              "v" ::= G "ret_swap16") ;;
                                                             ("$v" ::= V "v" ;;
                                                              "$a" ::= V "size" + 0 ;;
                                                              ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                              SKIP) ;;
                                                             G "ret_get_len" ::= 1 ;;
                                                             G "stk_top" ::= V "$sp" ;;
                                                             RET) (
                                                             IF (V "kind" ==? 29) (
                                                               (("$a" ::= V "ctx" + 16 ;;
                                                                 ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                                 "fn" ::= A "mem" (V "$a") ;;
                                                                 "fn$b" ::= A "mbase" (V "$a") ;;
                                                                 "fn$e" ::= A "mend" (V "$a")) ;;
                                                                IF (V "fn" ==? 1) (
                                                                  CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t4" + 0, V "t4$b", V "t4$e", 4] ;;
                                                                  "ok" ::= G "ret_src_read") (
                                                                  STOP)) ;;
                                                               WHEN (V "ok" ==? 0) (
                                                                 ("$v" ::= 9 ;;
                                                                  "$a" ::= V "ctx" + 0 ;;
                                                                  ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                  SKIP) ;;
                                                                 G "ret_get_len" ::= 0 ;;
                                                                 G "stk_top" ::= V "$sp" ;;
                                                                 RET) ;;
                                                               ("$a" ::= V "t4" + 0 ;;
                                                                ASSERT (V "t4$b" <=? V "t4" + 0 &&? V "t4" + 0 + 4 <=? V "t4$e") ;;
                                                                "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                               (CALL "swap32" [V "v"] ;;
                                                                "v" ::= G "ret_swap32") ;;
                                                               ("$v" ::= V "v" ;;
                                                                "$a" ::= V "size" + 0 ;;
                                                                ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                                SKIP) ;;
                                                               G "ret_get_len" ::= 1 ;;
                                                               G "stk_top" ::= V "$sp" ;;
                                                               RET) (
                                                               IF (V "kind" ==? 30) (
                                                                 (("$a" ::= V "ctx" + 16 ;;
                                                                   ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                                   "fn" ::= A "mem" (V "$a") ;;
                                                                   "fn$b" ::= A "mbase" (V "$a") ;;
                                                                   "fn$e" ::= A "mend" (V "$a")) ;;
                                                                  IF (V "fn" ==? 1) (
                                                                    CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t2" + 0, V "t2$b", V "t2$e", 2] ;;
                                                                    "ok" ::= G "ret_src_read") (
                                                                    STOP)) ;;
                                                                 WHEN (V "ok" ==? 0) (
                                                                   ("$v" ::= 9 ;;
                                                                    "$a" ::= V "ctx" + 0 ;;
                                                                    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                    SKIP) ;;
                                                                   G "ret_get_len" ::= 0 ;;
                                                                   G "stk_top" ::= V "$sp" ;;
                                                                   RET) ;;
                                                                 ("$a" ::= V "t2" + 0 ;;
                                                                  ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 2 <=? V "t2$e") ;;
                                                                  "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                                                                 (CALL "swap16" [V "v"] ;;
                                                                  "v" ::= G "ret_swap16") ;;
                                                                 ("$v" ::= V "v" ;;
                                                                  "$a" ::= V "size" + 0 ;;
                                                                  ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                                  SKIP) ;;
                                                                 G "ret_get_len" ::= 1 ;;
                                                                 G "stk_top" ::= V "$sp" ;;
                                                                 RET) (
                                                                 IF (V "kind" ==? 31) (
                                                                   (("$a" ::= V "ctx" + 16 ;;
                                                                     ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                                     "fn" ::= A "mem" (V "$a") ;;
                                                                     "fn$b" ::= A "mbase" (V "$a") ;;
                                                                     "fn$e" ::= A "mend" (V "$a")) ;;
                                                                    IF (V "fn" ==? 1) (
                                                                      CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t4" + 0, V "t4$b", V "t4$e", 4] ;;
                                                                      "ok" ::= G "ret_src_read") (
                                                                      STOP)) ;;
                                                                   WHEN (V "ok" ==? 0) (
                                                                     ("$v" ::= 9 ;;
                                                                      "$a" ::= V "ctx" + 0 ;;
                                                                      ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                      SKIP) ;;
                                                                     G "ret_get_len" ::= 0 ;;
                                                                     G "stk_top" ::= V "$sp" ;;
                                                                     RET) ;;
                                                                   ("$a" ::= V "t4" + 0 ;;
                                                                    ASSERT (V "t4$b" <=? V "t4" + 0 &&? V "t4" + 0 + 4 <=? V "t4$e") ;;
                                                                    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                   (CALL "swap32" [V "v"] ;;
                                                                    "v" ::= G "ret_swap32") ;;
                                                                   ("$v" ::= V "v" ;;
                                                                    "$a" ::= V "size" + 0 ;;
                                                                    ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                                    SKIP) ;;
                                                                   G "ret_get_len" ::= 1 ;;
                                                                   G "stk_top" ::= V "$sp" ;;
                                                                   RET) (
                                                                   IF (V "kind" ==? 32) (
                                                                     (("$a" ::= V "ctx" + 16 ;;
                                                                       ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                                       "fn" ::= A "mem" (V "$a") ;;
                                                                       "fn$b" ::= A "mbase" (V "$a") ;;
                                                                       "fn$e" ::= A "mend" (V "$a")) ;;
                                                                      IF (V "fn" ==? 1) (
                                                                        CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t2" + 0, V "t2$b", V "t2$e", 2] ;;
                                                                        "ok" ::= G "ret_src_read") (
                                                                        STOP)) ;;
                                                                     WHEN (V "ok" ==? 0) (
                                                                       ("$v" ::= 9 ;;
                                                                        "$a" ::= V "ctx" + 0 ;;
                                                                        ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                        SKIP) ;;
                                                                       G "ret_get_len" ::= 0 ;;
                                                                       G "stk_top" ::= V "$sp" ;;
                                                                       RET) ;;
                                                                     ("$a" ::= V "t2" + 0 ;;
                                                                      ASSERT (V "t2$b" <=? V "t2" + 0 &&? V "t2" + 0 + 2 <=? V "t2$e") ;;
                                                                      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                                                                     (CALL "swap16" [V "v"] ;;
                                                                      "v" ::= G "ret_swap16") ;;
                                                                     ("$v" ::= V "v" ;;
                                                                      "$a" ::= V "size" + 0 ;;
                                                                      ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                                      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                                      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                                      SKIP) ;;
                                                                     G "ret_get_len" ::= 1 ;;
                                                                     G "stk_top" ::= V "$sp" ;;
                                                                     RET) (
                                                                     IF (V "kind" ==? 33) (
                                                                       (("$a" ::= V "ctx" + 16 ;;
                                                                         ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                                         "fn" ::= A "mem" (V "$a") ;;
                                                                         "fn$b" ::= A "mbase" (V "$a") ;;
                                                                         "fn$e" ::= A "mend" (V "$a")) ;;
                                                                        IF (V "fn" ==? 1) (
                                                                          CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t4" + 0, V "t4$b", V "t4$e", 4] ;;
                                                                          "ok" ::= G "ret_src_read") (
                                                                          STOP)) ;;
                                                                       WHEN (V "ok" ==? 0) (
                                                                         ("$v" ::= 9 ;;
                                                                          "$a" ::= V "ctx" + 0 ;;
                                                                          ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                          SKIP) ;;
                                                                         G "ret_get_len" ::= 0 ;;
                                                                         G "stk_top" ::= V "$sp" ;;
                                                                         RET) ;;
                                                                       ("$a" ::= V "t4" + 0 ;;
                                                                        ASSERT (V "t4$b" <=? V "t4" + 0 &&? V "t4" + 0 + 4 <=? V "t4$e") ;;
                                                                        "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                       (CALL "swap32" [V "v"] ;;
                                                                        "v" ::= G "ret_swap32") ;;
                                                                       ("$v" ::= V "v" ;;
                                                                        "$a" ::= V "size" + 0 ;;
                                                                        ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                                        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                                        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                                        SKIP) ;;
                                                                       G "ret_get_len" ::= 1 ;;
                                                                       G "stk_top" ::= V "$sp" ;;
                                                                       RET) (
                                                                       IF (V "kind" ==? 34) (
                                                                         ("$v" ::= 0 ;;
                                                                          "$a" ::= V "size" + 0 ;;
                                                                          ASSERT (V "size$b" <=? V "size" + 0 &&? V "size" + 0 + 4 <=? V "size$e") ;;
                                                                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                                          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                                          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                                          SKIP) ;;
                                                                         G "ret_get_len" ::= 1 ;;
                                                                         G "stk_top" ::= V "$sp" ;;
                                                                         RET) (
                                                                         ("$v" ::= 13 ;;
                                                                          "$a" ::= V "ctx" + 0 ;;
                                                                          ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                                          SKIP) ;;
                                                                         G "ret_get_len" ::= 0 ;;
                                                                         G "stk_top" ::= V "$sp" ;;
                                                                         RET)))))))))))))))))))))))))))))))))))) ;;
  G "stk_top" ::= V "$sp"

def swap64Body : Cmd :=
  CALL "host_order" [] ;;
  WHEN (G "ret_host_order" ==? 0) (
    CALL "swap32" [BV.cast 32 (BV.lshr 64 (V "x") 32)] ;;
    "hi" ::= G "ret_swap32" ;;
    CALL "swap32" [BV.cast 32 (BV.band 64 (V "x") 4294967295)] ;;
    "lo" ::= G "ret_swap32" ;;
    G "ret_swap64" ::= BV.bor 64 (V "hi") (BV.shl 64 (V "lo") 32) ;;
    RET) ;;
  G "ret_swap64" ::= V "x" ;;
  RET

def sswap16Body : Cmd :=
  CALL "swap16" [BV.cast 16 (V "x")] ;;
  "r" ::= G "ret_swap16" ;;
  WHEN (V "r" >=? 32768) ("r" ::= V "r" - 65536) ;;
  G "ret_sswap16" ::= V "r" ;;
  RET

def sswap32Body : Cmd :=
  CALL "swap32" [BV.cast 32 (V "x")] ;;
  "r" ::= G "ret_swap32" ;;
  WHEN (V "r" >=? 2147483648) ("r" ::= V "r" - 4294967296) ;;
  G "ret_sswap32" ::= V "r" ;;
  RET

def sswap64Body : Cmd :=
  CALL "swap64" [BV.cast 64 (V "x")] ;;
  "r" ::= G "ret_swap64" ;;
  WHEN (V "r" >=? 9223372036854775808) ("r" ::= V "r" - 18446744073709551616) ;;
  G "ret_sswap64" ::= V "r" ;;
  RET

def get_f32Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("fb" ::= G "ret_alloca" + 0 ;;
    "fb$b" ::= G "ret_alloca$b" ;;
    "fb$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "fb" + 0 ;;
    ASSERT (V "fb$b" <=? V "fb" + 0 &&? V "fb" + 0 + 4 <=? V "fb$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "host_order" [] ;;
   IF (G "ret_host_order" ==? 0) (
     (("$a" ::= V "b" + 3 ;;
       ASSERT (V "b$b" <=? V "b" + 3 &&? V "b" + 3 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 0 ;;
      ASSERT (V "fb$b" <=? V "fb" + 0 &&? V "fb" + 0 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 2 ;;
       ASSERT (V "b$b" <=? V "b" + 2 &&? V "b" + 2 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 1 ;;
      ASSERT (V "fb$b" <=? V "fb" + 1 &&? V "fb" + 1 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 1 ;;
       ASSERT (V "b$b" <=? V "b" + 1 &&? V "b" + 1 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 2 ;;
      ASSERT (V "fb$b" <=? V "fb" + 2 &&? V "fb" + 2 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 0 ;;
       ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 3 ;;
      ASSERT (V "fb$b" <=? V "fb" + 3 &&? V "fb" + 3 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) (
     (("$a" ::= V "b" + 0 ;;
       ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 0 ;;
      ASSERT (V "fb$b" <=? V "fb" + 0 &&? V "fb" + 0 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 1 ;;
       ASSERT (V "b$b" <=? V "b" + 1 &&? V "b" + 1 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 1 ;;
      ASSERT (V "fb$b" <=? V "fb" + 1 &&? V "fb" + 1 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 2 ;;
       ASSERT (V "b$b" <=? V "b" + 2 &&? V "b" + 2 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 2 ;;
      ASSERT (V "fb$b" <=? V "fb" + 2 &&? V "fb" + 2 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 3 ;;
       ASSERT (V "b$b" <=? V "b" + 3 &&? V "b" + 3 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 3 ;;
      ASSERT (V "fb$b" <=? V "fb" + 3 &&? V "fb" + 3 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
   ("$a" ::= V "fb" + 0 ;;
    ASSERT (V "fb$b" <=? V "fb" + 0 &&? V "fb" + 0 + 4 <=? V "fb$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   G "ret_get_f32" ::= V "v" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_f64Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("fb" ::= G "ret_alloca" + 0 ;;
    "fb$b" ::= G "ret_alloca$b" ;;
    "fb$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "fb" + 0 ;;
    ASSERT (V "fb$b" <=? V "fb" + 0 &&? V "fb" + 0 + 8 <=? V "fb$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "host_order" [] ;;
   IF (G "ret_host_order" ==? 0) (
     (("$a" ::= V "b" + 7 ;;
       ASSERT (V "b$b" <=? V "b" + 7 &&? V "b" + 7 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 0 ;;
      ASSERT (V "fb$b" <=? V "fb" + 0 &&? V "fb" + 0 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 6 ;;
       ASSERT (V "b$b" <=? V "b" + 6 &&? V "b" + 6 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 1 ;;
      ASSERT (V "fb$b" <=? V "fb" + 1 &&? V "fb" + 1 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 5 ;;
       ASSERT (V "b$b" <=? V "b" + 5 &&? V "b" + 5 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 2 ;;
      ASSERT (V "fb$b" <=? V "fb" + 2 &&? V "fb" + 2 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 4 ;;
       ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 3 ;;
      ASSERT (V "fb$b" <=? V "fb" + 3 &&? V "fb" + 3 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 3 ;;
       ASSERT (V "b$b" <=? V "b" + 3 &&? V "b" + 3 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 4 ;;
      ASSERT (V "fb$b" <=? V "fb" + 4 &&? V "fb" + 4 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 2 ;;
       ASSERT (V "b$b" <=? V "b" + 2 &&? V "b" + 2 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 5 ;;
      ASSERT (V "fb$b" <=? V "fb" + 5 &&? V "fb" + 5 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 1 ;;
       ASSERT (V "b$b" <=? V "b" + 1 &&? V "b" + 1 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 6 ;;
      ASSERT (V "fb$b" <=? V "fb" + 6 &&? V "fb" + 6 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 0 ;;
       ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 7 ;;
      ASSERT (V "fb$b" <=? V "fb" + 7 &&? V "fb" + 7 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) (
     (("$a" ::= V "b" + 0 ;;
       ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 0 ;;
      ASSERT (V "fb$b" <=? V "fb" + 0 &&? V "fb" + 0 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 1 ;;
       ASSERT (V "b$b" <=? V "b" + 1 &&? V "b" + 1 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 1 ;;
      ASSERT (V "fb$b" <=? V "fb" + 1 &&? V "fb" + 1 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 2 ;;
       ASSERT (V "b$b" <=? V "b" + 2 &&? V "b" + 2 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 2 ;;
      ASSERT (V "fb$b" <=? V "fb" + 2 &&? V "fb" + 2 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 3 ;;
       ASSERT (V "b$b" <=? V "b" + 3 &&? V "b" + 3 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 3 ;;
      ASSERT (V "fb$b" <=? V "fb" + 3 &&? V "fb" + 3 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 4 ;;
       ASSERT (V "b$b" <=? V "b" + 4 &&? V "b" + 4 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 4 ;;
      ASSERT (V "fb$b" <=? V "fb" + 4 &&? V "fb" + 4 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 5 ;;
       ASSERT (V "b$b" <=? V "b" + 5 &&? V "b" + 5 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 5 ;;
      ASSERT (V "fb$b" <=? V "fb" + 5 &&? V "fb" + 5 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 6 ;;
       ASSERT (V "b$b" <=? V "b" + 6 &&? V "b" + 6 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 6 ;;
      ASSERT (V "fb$b" <=? V "fb" + 6 &&? V "fb" + 6 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (("$a" ::= V "b" + 7 ;;
       ASSERT (V "b$b" <=? V "b" + 7 &&? V "b" + 7 + 1 <=? V "b$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "fb" + 7 ;;
      ASSERT (V "fb$b" <=? V "fb" + 7 &&? V "fb" + 7 + 1 <=? V "fb$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     SKIP) ;;
   ("$a" ::= V "fb" + 0 ;;
    ASSERT (V "fb$b" <=? V "fb" + 0 &&? V "fb" + 0 + 8 <=? V "fb$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   G "ret_get_f64" ::= V "v" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_bodyBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("$a" ::= V "obj" + 0 ;;
    ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 1 <=? V "obj$e") ;;
    "ty" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "ty" ==? 0) (
     ("$v" ::= V "t" ;;
      "$a" ::= V "obj" + 8 ;;
      ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 1 <=? V "obj$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     G "ret_get_body" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     IF (V "ty" ==? 34) (
       "v" ::= V "t" ;;
       WHEN (V "v" >=? 128) ("v" ::= V "v" - 256) ;;
       ("$v" ::= V "v" ;;
        "$a" ::= V "obj" + 8 ;;
        ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 1 <=? V "obj$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       G "ret_get_body" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       IF (V "ty" ==? 4) (
         ("$v" ::= 0 ;;
          "$a" ::= V "obj" + 8 ;;
          ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 1 <=? V "obj$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         G "ret_get_body" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) (
         IF (V "ty" ==? 5) (
           IF (V "t" ==? 195) (
             ("$v" ::= 1 ;;
              "$a" ::= V "obj" + 8 ;;
              ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 1 <=? V "obj$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             G "ret_get_body" ::= 1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) (
             WHEN (V "t" ==? 194) (
               ("$v" ::= 0 ;;
                "$a" ::= V "obj" + 8 ;;
                ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 1 <=? V "obj$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               G "ret_get_body" ::= 1 ;;
               G "stk_top" ::= V "$sp" ;;
               RET)) ;;
           ("$v" ::= 17 ;;
            "$a" ::= V "ctx" + 0 ;;
            ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           G "ret_get_body" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) (
           IF (V "ty" ==? 14) (
             (("p" ::= V "obj" + 8 ;;
               "p$b" ::= V "obj$b" ;;
               "p$e" ::= V "obj$e") ;;
              (("$a" ::= V "ctx" + 16 ;;
                ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                "fn" ::= A "mem" (V "$a") ;;
                "fn$b" ::= A "mbase" (V "$a") ;;
                "fn$e" ::= A "mend" (V "$a")) ;;
               IF (V "fn" ==? 1) (
                 CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                 "ok" ::= G "ret_src_read") (
                 STOP)) ;;
              WHEN (V "ok" ==? 0) (
                ("$v" ::= 9 ;;
                 "$a" ::= V "ctx" + 0 ;;
                 ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) ;;
                G "ret_get_body" ::= 0 ;;
                G "stk_top" ::= V "$sp" ;;
                RET)) ;;
             G "ret_get_body" ::= 1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) (
             IF (V "ty" ==? 15) (
               (("p" ::= V "obj" + 8 ;;
                 "p$b" ::= V "obj$b" ;;
                 "p$e" ::= V "obj$e") ;;
                (("$a" ::= V "ctx" + 16 ;;
                  ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                  "fn" ::= A "mem" (V "$a") ;;
                  "fn$b" ::= A "mbase" (V "$a") ;;
                  "fn$e" ::= A "mend" (V "$a")) ;;
                 IF (V "fn" ==? 1) (
                   CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 2] ;;
                   "ok" ::= G "ret_src_read") (
                   STOP)) ;;
                WHEN (V "ok" ==? 0) (
                  ("$v" ::= 9 ;;
                   "$a" ::= V "ctx" + 0 ;;
                   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) ;;
                  G "ret_get_body" ::= 0 ;;
                  G "stk_top" ::= V "$sp" ;;
                  RET)) ;;
               ("$a" ::= V "obj" + 8 ;;
                ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
                "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
               CALL "swap16" [V "v"] ;;
               ("$v" ::= G "ret_swap16" ;;
                "$a" ::= V "obj" + 8 ;;
                ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                SKIP) ;;
               G "ret_get_body" ::= 1 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) (
               IF (V "ty" ==? 16) (
                 (("p" ::= V "obj" + 8 ;;
                   "p$b" ::= V "obj$b" ;;
                   "p$e" ::= V "obj$e") ;;
                  (("$a" ::= V "ctx" + 16 ;;
                    ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                    "fn" ::= A "mem" (V "$a") ;;
                    "fn$b" ::= A "mbase" (V "$a") ;;
                    "fn$e" ::= A "mend" (V "$a")) ;;
                   IF (V "fn" ==? 1) (
                     CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 4] ;;
                     "ok" ::= G "ret_src_read") (
                     STOP)) ;;
                  WHEN (V "ok" ==? 0) (
                    ("$v" ::= 9 ;;
                     "$a" ::= V "ctx" + 0 ;;
                     ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                     SKIP) ;;
                    G "ret_get_body" ::= 0 ;;
                    G "stk_top" ::= V "$sp" ;;
                    RET)) ;;
                 ("$a" ::= V "obj" + 8 ;;
                  ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 4 <=? V "obj$e") ;;
                  "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                 CALL "swap32" [V "v"] ;;
                 ("$v" ::= G "ret_swap32" ;;
                  "$a" ::= V "obj" + 8 ;;
                  ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 4 <=? V "obj$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  SKIP) ;;
                 G "ret_get_body" ::= 1 ;;
                 G "stk_top" ::= V "$sp" ;;
                 RET) (
                 IF (V "ty" ==? 17) (
                   (("p" ::= V "obj" + 8 ;;
                     "p$b" ::= V "obj$b" ;;
                     "p$e" ::= V "obj$e") ;;
                    (("$a" ::= V "ctx" + 16 ;;
                      ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                      "fn" ::= A "mem" (V "$a") ;;
                      "fn$b" ::= A "mbase" (V "$a") ;;
                      "fn$e" ::= A "mend" (V "$a")) ;;
                     IF (V "fn" ==? 1) (
                       CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 8] ;;
                       "ok" ::= G "ret_src_read") (
                       STOP)) ;;
                    WHEN (V "ok" ==? 0) (
                      ("$v" ::= 9 ;;
                       "$a" ::= V "ctx" + 0 ;;
                       ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                       SKIP) ;;
                      G "ret_get_body" ::= 0 ;;
                      G "stk_top" ::= V "$sp" ;;
                      RET)) ;;
                   ("$a" ::= V "obj" + 8 ;;
                    ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 8 <=? V "obj$e") ;;
                    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                   CALL "swap64" [V "v"] ;;
                   ("$v" ::= G "ret_swap64" ;;
                    "$a" ::= V "obj" + 8 ;;
                    ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 8 <=? V "obj$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                    SKIP) ;;
                   G "ret_get_body" ::= 1 ;;
                   G "stk_top" ::= V "$sp" ;;
                   RET) (
                   IF (V "ty" ==? 18) (
                     (("p" ::= V "obj" + 8 ;;
                       "p$b" ::= V "obj$b" ;;
                       "p$e" ::= V "obj$e") ;;
                      (("$a" ::= V "ctx" + 16 ;;
                        ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                        "fn" ::= A "mem" (V "$a") ;;
                        "fn$b" ::= A "mbase" (V "$a") ;;
                        "fn$e" ::= A "mend" (V "$a")) ;;
                       IF (V "fn" ==? 1) (
                         CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                         "ok" ::= G "ret_src_read") (
                         STOP)) ;;
                      WHEN (V "ok" ==? 0) (
                        ("$v" ::= 9 ;;
                         "$a" ::= V "ctx" + 0 ;;
                         ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                         SKIP) ;;
                        G "ret_get_body" ::= 0 ;;
                        G "stk_top" ::= V "$sp" ;;
                        RET)) ;;
                     G "ret_get_body" ::= 1 ;;
                     G "stk_top" ::= V "$sp" ;;
                     RET) (
                     IF (V "ty" ==? 19) (
                       (("p" ::= V "obj" + 8 ;;
                         "p$b" ::= V "obj$b" ;;
                         "p$e" ::= V "obj$e") ;;
                        (("$a" ::= V "ctx" + 16 ;;
                          ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                          "fn" ::= A "mem" (V "$a") ;;
                          "fn$b" ::= A "mbase" (V "$a") ;;
                          "fn$e" ::= A "mend" (V "$a")) ;;
                         IF (V "fn" ==? 1) (
                           CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 2] ;;
                           "ok" ::= G "ret_src_read") (
                           STOP)) ;;
                        WHEN (V "ok" ==? 0) (
                          ("$v" ::= 9 ;;
                           "$a" ::= V "ctx" + 0 ;;
                           ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                           SKIP) ;;
                          G "ret_get_body" ::= 0 ;;
                          G "stk_top" ::= V "$sp" ;;
                          RET)) ;;
                       (("$a" ::= V "obj" + 8 ;;
                         ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
                         "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                        WHEN (V "v" >=? 32768) ("v" ::= V "v" - 65536)) ;;
                       CALL "sswap16" [V "v"] ;;
                       ("$v" ::= G "ret_sswap16" ;;
                        "$a" ::= V "obj" + 8 ;;
                        ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                        SKIP) ;;
                       G "ret_get_body" ::= 1 ;;
                       G "stk_top" ::= V "$sp" ;;
                       RET) (
                       IF (V "ty" ==? 20) (
                         (("p" ::= V "obj" + 8 ;;
                           "p$b" ::= V "obj$b" ;;
                           "p$e" ::= V "obj$e") ;;
                          (("$a" ::= V "ctx" + 16 ;;
                            ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                            "fn" ::= A "mem" (V "$a") ;;
                            "fn$b" ::= A "mbase" (V "$a") ;;
                            "fn$e" ::= A "mend" (V "$a")) ;;
                           IF (V "fn" ==? 1) (
                             CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 4] ;;
                             "ok" ::= G "ret_src_read") (
                             STOP)) ;;
                          WHEN (V "ok" ==? 0) (
                            ("$v" ::= 9 ;;
                             "$a" ::= V "ctx" + 0 ;;
                             ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                             SKIP) ;;
                            G "ret_get_body" ::= 0 ;;
                            G "stk_top" ::= V "$sp" ;;
                            RET)) ;;
                         (("$a" ::= V "obj" + 8 ;;
                           ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 4 <=? V "obj$e") ;;
                           "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                          WHEN (V "v" >=? 2147483648) ("v" ::= V "v" - 4294967296)) ;;
                         CALL "sswap32" [V "v"] ;;
                         ("$v" ::= G "ret_sswap32" ;;
                          "$a" ::= V "obj" + 8 ;;
                          ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 4 <=? V "obj$e") ;;
                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                          SKIP) ;;
                         G "ret_get_body" ::= 1 ;;
                         G "stk_top" ::= V "$sp" ;;
                         RET) (
                         IF (V "ty" ==? 21) (
                           (("p" ::= V "obj" + 8 ;;
                             "p$b" ::= V "obj$b" ;;
                             "p$e" ::= V "obj$e") ;;
                            (("$a" ::= V "ctx" + 16 ;;
                              ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                              "fn" ::= A "mem" (V "$a") ;;
                              "fn$b" ::= A "mbase" (V "$a") ;;
                              "fn$e" ::= A "mend" (V "$a")) ;;
                             IF (V "fn" ==? 1) (
                               CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 8] ;;
                               "ok" ::= G "ret_src_read") (
                               STOP)) ;;
                            WHEN (V "ok" ==? 0) (
                              ("$v" ::= 9 ;;
                               "$a" ::= V "ctx" + 0 ;;
                               ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                               SKIP) ;;
                              G "ret_get_body" ::= 0 ;;
                              G "stk_top" ::= V "$sp" ;;
                              RET)) ;;
                           (("$a" ::= V "obj" + 8 ;;
                             ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 8 <=? V "obj$e") ;;
                             "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                            WHEN (V "v" >=? 9223372036854775808) (
                              "v" ::= V "v" - 18446744073709551616)) ;;
                           CALL "sswap64" [V "v"] ;;
                           ("$v" ::= G "ret_sswap64" ;;
                            "$a" ::= V "obj" + 8 ;;
                            ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 8 <=? V "obj$e") ;;
                            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                            "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                            "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                            "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                            "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                            SKIP) ;;
                           G "ret_get_body" ::= 1 ;;
                           G "stk_top" ::= V "$sp" ;;
                           RET) (
                           IF (V "ty" ==? 12) (
                             CALL "alloca" [4] ;;
                             ("fb" ::= G "ret_alloca" + 0 ;;
                              "fb$b" ::= G "ret_alloca$b" ;;
                              "fb$e" ::= G "ret_alloca$e") ;;
                             (("$a" ::= V "ctx" + 16 ;;
                               ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                               "fn" ::= A "mem" (V "$a") ;;
                               "fn$b" ::= A "mbase" (V "$a") ;;
                               "fn$e" ::= A "mend" (V "$a")) ;;
                              IF (V "fn" ==? 1) (
                                CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "fb" + 0, V "fb$b", V "fb$e", 4] ;;
                                "ok" ::= G "ret_src_read") (
                                STOP)) ;;
                             WHEN (V "ok" ==? 0) (
                               ("$v" ::= 9 ;;
                                "$a" ::= V "ctx" + 0 ;;
                                ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                SKIP) ;;
                               G "ret_get_body" ::= 0 ;;
                               G "stk_top" ::= V "$sp" ;;
                               RET) ;;
                             CALL "get_f32" [V "fb" + 0, V "fb$b", V "fb$e"] ;;
                             ("$v" ::= G "ret_get_f32" ;;
                              "$a" ::= V "obj" + 8 ;;
                              ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 4 <=? V "obj$e") ;;
                              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                              SKIP) ;;
                             G "ret_get_body" ::= 1 ;;
                             G "stk_top" ::= V "$sp" ;;
                             RET) (
                             IF (V "ty" ==? 13) (
                               CALL "alloca" [8] ;;
                               ("fb" ::= G "ret_alloca" + 0 ;;
                                "fb$b" ::= G "ret_alloca$b" ;;
                                "fb$e" ::= G "ret_alloca$e") ;;
                               (("$a" ::= V "ctx" + 16 ;;
                                 ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                 "fn" ::= A "mem" (V "$a") ;;
                                 "fn$b" ::= A "mbase" (V "$a") ;;
                                 "fn$e" ::= A "mend" (V "$a")) ;;
                                IF (V "fn" ==? 1) (
                                  CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "fb" + 0, V "fb$b", V "fb$e", 8] ;;
                                  "ok" ::= G "ret_src_read") (
                                  STOP)) ;;
                               WHEN (V "ok" ==? 0) (
                                 ("$v" ::= 9 ;;
                                  "$a" ::= V "ctx" + 0 ;;
                                  ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                  SKIP) ;;
                                 G "ret_get_body" ::= 0 ;;
                                 G "stk_top" ::= V "$sp" ;;
                                 RET) ;;
                               CALL "get_f64" [V "fb" + 0, V "fb$b", V "fb$e"] ;;
                               ("$v" ::= G "ret_get_f64" ;;
                                "$a" ::= V "obj" + 8 ;;
                                ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 8 <=? V "obj$e") ;;
                                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                                SKIP) ;;
                               G "ret_get_body" ::= 1 ;;
                               G "stk_top" ::= V "$sp" ;;
                               RET) (
                               IF (V "ty" ==? 6 ||? (V "ty" ==? 7 ||? V "ty" ==? 8)) (
                                 ("p" ::= V "obj" + 8 ;;
                                  "p$b" ::= V "obj$b" ;;
                                  "p$e" ::= V "obj$e") ;;
                                 CALL "get_len" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t", V "ty", V "p" + 0, V "p$b", V "p$e"] ;;
                                 G "ret_get_body" ::= G "ret_get_len" ;;
                                 G "stk_top" ::= V "$sp" ;;
                                 RET) (
                                 IF (V "ty" ==? 3 ||? (V "ty" ==? 27 ||? (V "ty" ==? 28 ||? V "ty" ==? 29))) (
                                   ("p" ::= V "obj" + 8 ;;
                                    "p$b" ::= V "obj$b" ;;
                                    "p$e" ::= V "obj$e") ;;
                                   CALL "get_len" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t", V "ty", V "p" + 0, V "p$b", V "p$e"] ;;
                                   G "ret_get_body" ::= G "ret_get_len" ;;
                                   G "stk_top" ::= V "$sp" ;;
                                   RET) (
                                   IF (V "ty" ==? 2 ||? (V "ty" ==? 30 ||? V "ty" ==? 31)) (
                                     ("p" ::= V "obj" + 8 ;;
                                      "p$b" ::= V "obj$b" ;;
                                      "p$e" ::= V "obj$e") ;;
                                     CALL "get_len" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t", V "ty", V "p" + 0, V "p$b", V "p$e"] ;;
                                     G "ret_get_body" ::= G "ret_get_len" ;;
                                     G "stk_top" ::= V "$sp" ;;
                                     RET) (
                                     IF (V "ty" ==? 1 ||? (V "ty" ==? 32 ||? V "ty" ==? 33)) (
                                       ("p" ::= V "obj" + 8 ;;
                                        "p$b" ::= V "obj$b" ;;
                                        "p$e" ::= V "obj$e") ;;
                                       CALL "get_len" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t", V "ty", V "p" + 0, V "p$b", V "p$e"] ;;
                                       G "ret_get_body" ::= G "ret_get_len" ;;
                                       G "stk_top" ::= V "$sp" ;;
                                       RET) (
                                       IF (V "ty" ==? 22) (
                                         (("p" ::= V "obj" + 8 ;;
                                           "p$b" ::= V "obj$b" ;;
                                           "p$e" ::= V "obj$e") ;;
                                          (("$a" ::= V "ctx" + 16 ;;
                                            ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                            "fn" ::= A "mem" (V "$a") ;;
                                            "fn$b" ::= A "mbase" (V "$a") ;;
                                            "fn$e" ::= A "mend" (V "$a")) ;;
                                           IF (V "fn" ==? 1) (
                                             CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                                             "ok" ::= G "ret_src_read") (
                                             STOP)) ;;
                                          WHEN (V "ok" ==? 0) (
                                            ("$v" ::= 11 ;;
                                             "$a" ::= V "ctx" + 0 ;;
                                             ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                             SKIP) ;;
                                            G "ret_get_body" ::= 0 ;;
                                            G "stk_top" ::= V "$sp" ;;
                                            RET)) ;;
                                         ("$v" ::= 1 ;;
                                          "$a" ::= V "obj" + 12 ;;
                                          ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 4 <=? V "obj$e") ;;
                                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                          SKIP) ;;
                                         G "ret_get_body" ::= 1 ;;
                                         G "stk_top" ::= V "$sp" ;;
                                         RET) (
                                         IF (V "ty" ==? 23) (
                                           (("p" ::= V "obj" + 8 ;;
                                             "p$b" ::= V "obj$b" ;;
                                             "p$e" ::= V "obj$e") ;;
                                            (("$a" ::= V "ctx" + 16 ;;
                                              ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                              "fn" ::= A "mem" (V "$a") ;;
                                              "fn$b" ::= A "mbase" (V "$a") ;;
                                              "fn$e" ::= A "mend" (V "$a")) ;;
                                             IF (V "fn" ==? 1) (
                                               CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                                               "ok" ::= G "ret_src_read") (
                                               STOP)) ;;
                                            WHEN (V "ok" ==? 0) (
                                              ("$v" ::= 11 ;;
                                               "$a" ::= V "ctx" + 0 ;;
                                               ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                               SKIP) ;;
                                              G "ret_get_body" ::= 0 ;;
                                              G "stk_top" ::= V "$sp" ;;
                                              RET)) ;;
                                           ("$v" ::= 2 ;;
                                            "$a" ::= V "obj" + 12 ;;
                                            ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 4 <=? V "obj$e") ;;
                                            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                            SKIP) ;;
                                           G "ret_get_body" ::= 1 ;;
                                           G "stk_top" ::= V "$sp" ;;
                                           RET) (
                                           IF (V "ty" ==? 24) (
                                             (("p" ::= V "obj" + 8 ;;
                                               "p$b" ::= V "obj$b" ;;
                                               "p$e" ::= V "obj$e") ;;
                                              (("$a" ::= V "ctx" + 16 ;;
                                                ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                "fn" ::= A "mem" (V "$a") ;;
                                                "fn$b" ::= A "mbase" (V "$a") ;;
                                                "fn$e" ::= A "mend" (V "$a")) ;;
                                               IF (V "fn" ==? 1) (
                                                 CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                                                 "ok" ::= G "ret_src_read") (
                                                 STOP)) ;;
                                              WHEN (V "ok" ==? 0) (
                                                ("$v" ::= 11 ;;
                                                 "$a" ::= V "ctx" + 0 ;;
                                                 ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                 SKIP) ;;
                                                G "ret_get_body" ::= 0 ;;
                                                G "stk_top" ::= V "$sp" ;;
                                                RET)) ;;
                                             ("$v" ::= 4 ;;
                                              "$a" ::= V "obj" + 12 ;;
                                              ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 4 <=? V "obj$e") ;;
                                              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                              SKIP) ;;
                                             G "ret_get_body" ::= 1 ;;
                                             G "stk_top" ::= V "$sp" ;;
                                             RET) (
                                             IF (V "ty" ==? 25) (
                                               (("p" ::= V "obj" + 8 ;;
                                                 "p$b" ::= V "obj$b" ;;
                                                 "p$e" ::= V "obj$e") ;;
                                                (("$a" ::= V "ctx" + 16 ;;
                                                  ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                  "fn" ::= A "mem" (V "$a") ;;
                                                  "fn$b" ::= A "mbase" (V "$a") ;;
                                                  "fn$e" ::= A "mend" (V "$a")) ;;
                                                 IF (V "fn" ==? 1) (
                                                   CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                                                   "ok" ::= G "ret_src_read") (
                                                   STOP)) ;;
                                                WHEN (V "ok" ==? 0) (
                                                  ("$v" ::= 11 ;;
                                                   "$a" ::= V "ctx" + 0 ;;
                                                   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                   SKIP) ;;
                                                  G "ret_get_body" ::= 0 ;;
                                                  G "stk_top" ::= V "$sp" ;;
                                                  RET)) ;;
                                               ("$v" ::= 8 ;;
                                                "$a" ::= V "obj" + 12 ;;
                                                ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 4 <=? V "obj$e") ;;
                                                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                SKIP) ;;
                                               G "ret_get_body" ::= 1 ;;
                                               G "stk_top" ::= V "$sp" ;;
                                               RET) (
                                               IF (V "ty" ==? 26) (
                                                 (("p" ::= V "obj" + 8 ;;
                                                   "p$b" ::= V "obj$b" ;;
                                                   "p$e" ::= V "obj$e") ;;
                                                  (("$a" ::= V "ctx" + 16 ;;
                                                    ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                    "fn" ::= A "mem" (V "$a") ;;
                                                    "fn$b" ::= A "mbase" (V "$a") ;;
                                                    "fn$e" ::= A "mend" (V "$a")) ;;
                                                   IF (V "fn" ==? 1) (
                                                     CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                                                     "ok" ::= G "ret_src_read") (
                                                     STOP)) ;;
                                                  WHEN (V "ok" ==? 0) (
                                                    ("$v" ::= 11 ;;
                                                     "$a" ::= V "ctx" + 0 ;;
                                                     ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                     SKIP) ;;
                                                    G "ret_get_body" ::= 0 ;;
                                                    G "stk_top" ::= V "$sp" ;;
                                                    RET)) ;;
                                                 ("$v" ::= 16 ;;
                                                  "$a" ::= V "obj" + 12 ;;
                                                  ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 4 <=? V "obj$e") ;;
                                                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                                  SKIP) ;;
                                                 G "ret_get_body" ::= 1 ;;
                                                 G "stk_top" ::= V "$sp" ;;
                                                 RET) (
                                                 IF (V "ty" ==? 9) (
                                                   ("p" ::= V "obj" + 12 ;;
                                                    "p$b" ::= V "obj$b" ;;
                                                    "p$e" ::= V "obj$e") ;;
                                                   CALL "get_len" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t", V "ty", V "p" + 0, V "p$b", V "p$e"] ;;
                                                   WHEN (G "ret_get_len" ==? 0) (
                                                     G "ret_get_body" ::= 0 ;;
                                                     G "stk_top" ::= V "$sp" ;;
                                                     RET) ;;
                                                   (("p" ::= V "obj" + 8 ;;
                                                     "p$b" ::= V "obj$b" ;;
                                                     "p$e" ::= V "obj$e") ;;
                                                    (("$a" ::= V "ctx" + 16 ;;
                                                      ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                      "fn" ::= A "mem" (V "$a") ;;
                                                      "fn$b" ::= A "mbase" (V "$a") ;;
                                                      "fn$e" ::= A "mend" (V "$a")) ;;
                                                     IF (V "fn" ==? 1) (
                                                       CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                                                       "ok" ::= G "ret_src_read") (
                                                       STOP)) ;;
                                                    WHEN (V "ok" ==? 0) (
                                                      ("$v" ::= 11 ;;
                                                       "$a" ::= V "ctx" + 0 ;;
                                                       ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                       SKIP) ;;
                                                      G "ret_get_body" ::= 0 ;;
                                                      G "stk_top" ::= V "$sp" ;;
                                                      RET)) ;;
                                                   G "ret_get_body" ::= 1 ;;
                                                   G "stk_top" ::= V "$sp" ;;
                                                   RET) (
                                                   IF (V "ty" ==? 10) (
                                                     ("p" ::= V "obj" + 12 ;;
                                                      "p$b" ::= V "obj$b" ;;
                                                      "p$e" ::= V "obj$e") ;;
                                                     CALL "get_len" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t", V "ty", V "p" + 0, V "p$b", V "p$e"] ;;
                                                     WHEN (G "ret_get_len" ==? 0) (
                                                       G "ret_get_body" ::= 0 ;;
                                                       G "stk_top" ::= V "$sp" ;;
                                                       RET) ;;
                                                     (("p" ::= V "obj" + 8 ;;
                                                       "p$b" ::= V "obj$b" ;;
                                                       "p$e" ::= V "obj$e") ;;
                                                      (("$a" ::= V "ctx" + 16 ;;
                                                        ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                        "fn" ::= A "mem" (V "$a") ;;
                                                        "fn$b" ::= A "mbase" (V "$a") ;;
                                                        "fn$e" ::= A "mend" (V "$a")) ;;
                                                       IF (V "fn" ==? 1) (
                                                         CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                                                         "ok" ::= G "ret_src_read") (
                                                         STOP)) ;;
                                                      WHEN (V "ok" ==? 0) (
                                                        ("$v" ::= 11 ;;
                                                         "$a" ::= V "ctx" + 0 ;;
                                                         ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                         SKIP) ;;
                                                        G "ret_get_body" ::= 0 ;;
                                                        G "stk_top" ::= V "$sp" ;;
                                                        RET)) ;;
                                                     G "ret_get_body" ::= 1 ;;
                                                     G "stk_top" ::= V "$sp" ;;
                                                     RET) (
                                                     WHEN (V "ty" ==? 11) (
                                                       ("p" ::= V "obj" + 12 ;;
                                                        "p$b" ::= V "obj$b" ;;
                                                        "p$e" ::= V "obj$e") ;;
                                                       CALL "get_len" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t", V "ty", V "p" + 0, V "p$b", V "p$e"] ;;
                                                       WHEN (G "ret_get_len" ==? 0) (
                                                         G "ret_get_body" ::= 0 ;;
                                                         G "stk_top" ::= V "$sp" ;;
                                                         RET) ;;
                                                       (("p" ::= V "obj" + 8 ;;
                                                         "p$b" ::= V "obj$b" ;;
                                                         "p$e" ::= V "obj$e") ;;
                                                        (("$a" ::= V "ctx" + 16 ;;
                                                          ASSERT (V "ctx$b" <=? V "ctx" + 16 &&? V "ctx" + 16 + 8 <=? V "ctx$e") ;;
                                                          "fn" ::= A "mem" (V "$a") ;;
                                                          "fn$b" ::= A "mbase" (V "$a") ;;
                                                          "fn$e" ::= A "mend" (V "$a")) ;;
                                                         IF (V "fn" ==? 1) (
                                                           CALL "src_read" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "p" + 0, V "p$b", V "p$e", 1] ;;
                                                           "ok" ::= G "ret_src_read") (
                                                           STOP)) ;;
                                                        WHEN (V "ok" ==? 0) (
                                                          ("$v" ::= 11 ;;
                                                           "$a" ::= V "ctx" + 0 ;;
                                                           ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
                                                           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                                           SKIP) ;;
                                                          G "ret_get_body" ::= 0 ;;
                                                          G "stk_top" ::= V "$sp" ;;
                                                          RET)) ;;
                                                       G "ret_get_body" ::= 1 ;;
                                                       G "stk_top" ::= V "$sp" ;;
                                                       RET)))))))))))))))))))))))))) ;;
   ("$v" ::= 13 ;;
    "$a" ::= V "ctx" + 0 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "ret_get_body" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_itemBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("tag" ::= G "ret_alloca" + 0 ;;
    "tag$b" ::= G "ret_alloca$b" ;;
    "tag$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "tag" + 0 ;;
    ASSERT (V "tag$b" <=? V "tag" + 0 &&? V "tag" + 0 + 1 <=? V "tag$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "get_tag" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "tag" + 0, V "tag$b", V "tag$e"] ;;
   WHEN (G "ret_get_tag" ==? 0) (
     G "ret_get_item" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "tag" + 0 ;;
    ASSERT (V "tag$b" <=? V "tag" + 0 &&? V "tag" + 0 + 1 <=? V "tag$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("p" ::= V "obj" + 0 ;;
    "p$b" ::= V "obj$b" ;;
    "p$e" ::= V "obj$e") ;;
   CALL "tag_kind" [V "t", V "p" + 0, V "p$b", V "p$e"] ;;
   WHEN (G "ret_tag_kind" ==? 0) (
     ("$v" ::= 13 ;;
      "$a" ::= V "ctx" + 0 ;;
      ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     G "ret_get_item" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "tag" + 0 ;;
    ASSERT (V "tag$b" <=? V "tag" + 0 &&? V "tag" + 0 + 1 <=? V "tag$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * 0) ;;
   CALL "get_body" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t", V "obj" + 0, V "obj$b", V "obj$e"] ;;
   G "ret_get_item" ::= G "ret_get_body" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_i64Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [16] ;;
   ("obj" ::= G "ret_alloca" + 0 ;;
    "obj$b" ::= G "ret_alloca$b" ;;
    "obj$e" ::= G "ret_alloca$e") ;;
   CALL "get_item" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "obj" + 0, V "obj$b", V "obj$e"] ;;
   WHEN (G "ret_get_item" ==? 0) (
     G "ret_get_i64" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "obj" + 0 ;;
    ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 1 <=? V "obj$e") ;;
    "ty" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "ty" ==? 0 ||? (V "ty" ==? 34 ||? V "ty" ==? 18)) (
     (("$a" ::= V "obj" + 8 ;;
       ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 1 <=? V "obj$e") ;;
       "v" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "v" >=? 128) ("v" ::= V "v" - 256)) ;;
     ("$v" ::= V "v" ;;
      "$a" ::= V "d" + 0 ;;
      ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     G "ret_get_i64" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     IF (V "ty" ==? 14) (
       ("$a" ::= V "obj" + 8 ;;
        ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 1 <=? V "obj$e") ;;
        "v" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$v" ::= V "v" ;;
        "$a" ::= V "d" + 0 ;;
        ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
        "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
        "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
        "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
        SKIP) ;;
       G "ret_get_i64" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       IF (V "ty" ==? 19) (
         (("$a" ::= V "obj" + 8 ;;
           ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
           "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          WHEN (V "v" >=? 32768) ("v" ::= V "v" - 65536)) ;;
         ("$v" ::= V "v" ;;
          "$a" ::= V "d" + 0 ;;
          ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
          "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
          "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
          "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
          SKIP) ;;
         G "ret_get_i64" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) (
         IF (V "ty" ==? 15) (
           ("$a" ::= V "obj" + 8 ;;
            ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
            "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
           ("$v" ::= V "v" ;;
            "$a" ::= V "d" + 0 ;;
            ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
            "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
            "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
            "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
            "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
            "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
            SKIP) ;;
           G "ret_get_i64" ::= 1 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) (
           IF (V "ty" ==? 20) (
             (("$a" ::= V "obj" + 8 ;;
               ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 4 <=? V "obj$e") ;;
               "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
              WHEN (V "v" >=? 2147483648) ("v" ::= V "v" - 4294967296)) ;;
             ("$v" ::= V "v" ;;
              "$a" ::= V "d" + 0 ;;
              ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
              "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
              "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
              "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
              "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
              "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
              SKIP) ;;
             G "ret_get_i64" ::= 1 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) (
             IF (V "ty" ==? 16) (
               ("$a" ::= V "obj" + 8 ;;
                ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 4 <=? V "obj$e") ;;
                "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               ("$v" ::= V "v" ;;
                "$a" ::= V "d" + 0 ;;
                ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                SKIP) ;;
               G "ret_get_i64" ::= 1 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) (
               IF (V "ty" ==? 21) (
                 (("$a" ::= V "obj" + 8 ;;
                   ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 8 <=? V "obj$e") ;;
                   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                  WHEN (V "v" >=? 9223372036854775808) ("v" ::= V "v" - 18446744073709551616)) ;;
                 ("$v" ::= V "v" ;;
                  "$a" ::= V "d" + 0 ;;
                  ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                  SKIP) ;;
                 G "ret_get_i64" ::= 1 ;;
                 G "stk_top" ::= V "$sp" ;;
                 RET) (
                 WHEN (V "ty" ==? 17) (
                   ("$a" ::= V "obj" + 8 ;;
                    ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 8 <=? V "obj$e") ;;
                    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                   WHEN (V "v" <=? 9223372036854775807) (
                     ("$a" ::= V "obj" + 8 ;;
                      ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 8 <=? V "obj$e") ;;
                      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                     ("$v" ::= V "v" ;;
                      "$a" ::= V "d" + 0 ;;
                      ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
                      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
                      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
                      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
                      SKIP) ;;
                     G "ret_get_i64" ::= 1 ;;
                     G "stk_top" ::= V "$sp" ;;
                     RET))))))))) ;;
   ("$v" ::= 13 ;;
    "$a" ::= V "ctx" + 0 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "ret_get_i64" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_intBody : Cmd :=
  CALL "get_i64" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "d" + 0, V "d$b", V "d$e"] ;;
  G "ret_get_int" ::= G "ret_get_i64" ;;
  RET

/-- One signed integer read from the stream (the whole input) into a zeroed
64-bit cell: `get_int(ctx, d)` calls `get_i64`, which reads an item into a
16-byte stack record and converts any integer kind whose value fits a signed
64-bit integer; any other kind, or an unsigned 64-bit value above the signed
maximum, is `E_BAD_KIND`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_host_order" : GVar), ("ret_swap16" : GVar), ("ret_swap32" : GVar), ("ret_src_read" : GVar), ("ret_get_byte" : GVar), ("ret_get_tag" : GVar), ("ret_tag_kind" : GVar), ("ret_get_len" : GVar), ("ret_swap64" : GVar), ("ret_sswap16" : GVar), ("ret_sswap32" : GVar), ("ret_sswap64" : GVar), ("ret_get_f32" : GVar), ("ret_get_f64" : GVar), ("ret_get_body" : GVar), ("ret_get_item" : GVar), ("h_mb" : GVar), ("h_mb$b" : GVar), ("h_mb$e" : GVar), ("h_ctx" : GVar), ("h_ctx$b" : GVar), ("h_ctx$e" : GVar), ("h_rd" : GVar), ("h_rd$b" : GVar), ("h_rd$e" : GVar), ("h_sk" : GVar), ("h_sk$b" : GVar), ("h_sk$e" : GVar), ("h_wr" : GVar), ("h_wr$b" : GVar), ("h_wr$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("ret_get_i64" : GVar), ("ret_get_int" : GVar), ("h_r" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar)]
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
    (("host_order", proc [] ["one", "one$b", "one$e", "c", "$a", "$v", "$sp"] host_orderBody) : PName × Proc),
    (("swap16", proc ["x"] ["$a", "$v"] swap16Body) : PName × Proc),
    (("swap32", proc ["x"] ["hi", "lo", "$a", "$v"] swap32Body) : PName × Proc),
    (("ctx_setup", proc ["ctx", "ctx$b", "ctx$e", "stream", "stream$b", "stream$e", "rd", "rd$b", "rd$e", "sk", "sk$b", "sk$e", "wr", "wr$b", "wr$e"] ["$a", "$v"] ctx_setupBody) : PName × Proc),
    (("src_read", proc ["ctx", "ctx$b", "ctx$e", "dst", "dst$b", "dst$e", "limit"] ["b", "b$b", "b$e", "d", "d$b", "d$e", "sz", "ps", "$a", "$v"] src_readBody) : PName × Proc),
    (("get_byte", proc ["ctx", "ctx$b", "ctx$e", "x", "x$b", "x$e"] ["fn", "fn$b", "fn$e", "ok", "$a", "$v"] get_byteBody) : PName × Proc),
    (("get_tag", proc ["ctx", "ctx$b", "ctx$e", "tag", "tag$b", "tag$e"] ["$a", "$v"] get_tagBody) : PName × Proc),
    (("tag_kind", proc ["t", "kind", "kind$b", "kind$e"] ["$a", "$v"] tag_kindBody) : PName × Proc),
    (("get_len", proc ["ctx", "ctx$b", "ctx$e", "t", "kind", "size", "size$b", "size$e"] [("t1" : Var), ("t1$b" : Var), ("t1$e" : Var), ("t2" : Var), ("t2$b" : Var), ("t2$e" : Var), ("t4" : Var), ("t4$b" : Var), ("t4$e" : Var), ("fn" : Var), ("fn$b" : Var), ("fn$e" : Var), ("ok" : Var), ("v" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] get_lenBody) : PName × Proc),
    (("swap64", proc ["x"] ["hi", "lo", "$a", "$v"] swap64Body) : PName × Proc),
    (("sswap16", proc ["x"] ["r", "$a", "$v"] sswap16Body) : PName × Proc),
    (("sswap32", proc ["x"] ["r", "$a", "$v"] sswap32Body) : PName × Proc),
    (("sswap64", proc ["x"] ["r", "$a", "$v"] sswap64Body) : PName × Proc),
    (("get_f32", proc ["b", "b$b", "b$e"] ["fb", "fb$b", "fb$e", "c", "v", "$a", "$v", "$sp"] get_f32Body) : PName × Proc),
    (("get_f64", proc ["b", "b$b", "b$e"] ["fb", "fb$b", "fb$e", "c", "v", "$a", "$v", "$sp"] get_f64Body) : PName × Proc),
    (("get_body", proc ["ctx", "ctx$b", "ctx$e", "t", "obj", "obj$b", "obj$e"] ["p", "p$b", "p$e", "fb", "fb$b", "fb$e", "fn", "fn$b", "fn$e", "ty", "ok", "v", "$a", "$v", "$sp"] get_bodyBody) : PName × Proc),
    (("get_item", proc ["ctx", "ctx$b", "ctx$e", "obj", "obj$b", "obj$e"] ["tag", "tag$b", "tag$e", "p", "p$b", "p$e", "t", "$a", "$v", "$sp"] get_itemBody) : PName × Proc),
    (("get_i64", proc ["ctx", "ctx$b", "ctx$e", "d", "d$b", "d$e"] ["obj", "obj$b", "obj$e", "ty", "v", "$a", "$v", "$sp"] get_i64Body) : PName × Proc),
    (("get_int", proc ["ctx", "ctx$b", "ctx$e", "d", "d$b", "d$e"] ["$a", "$v"] get_intBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T261
