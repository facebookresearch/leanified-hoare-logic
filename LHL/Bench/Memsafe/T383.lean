/-
  memsafe benchmark `memsafe_383`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T383Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T383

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
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_cap" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_cap" ::= BV.mul 64 2 (G "h_cap") ;;
    CALL "malloc" [G "h_cap"] ;;
    (G "h_out" ::= G "ret_malloc" + 0 ;;
     G "h_out$b" ::= G "ret_malloc$b" ;;
     G "h_out$e" ::= G "ret_malloc$e") ;;
    ((G "h_p" ::= G "h_out" + 0 ;;
      G "h_p$b" ::= G "h_out$b" ;;
      G "h_p$e" ::= G "h_out$e") ;;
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
     ("$v" ::= G "h_cap" ;;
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
    (G "h_src" ::= G "$in" + 1 ;;
     G "h_src$b" ::= G "$in$b" ;;
     G "h_src$e" ::= G "$in$e") ;;
    CALL "put_text" [G "h_ctx" + 0, G "h_ctx$b", G "h_ctx$e", G "h_src" + 0, G "h_src$b", G "h_src$e", BV.cast 32 (BV.sub 64 (G "$n") 1)] ;;
    G "h_r" ::= G "ret_put_text")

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

def dst_writeBody : Cmd :=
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
  WHEN (BV.sub 64 (V "sz") (V "ps") <? V "count") (
    G "ret_dst_write" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "ps" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "memcpy" [V "d" + V "ps", V "d$b", V "d$e", V "src" + 0, V "src$b", V "src$e", V "count"] ;;
  ("$a" ::= V "b" + 16 ;;
   ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
   "ps" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "ps") (V "count") ;;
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
  G "ret_dst_write" ::= V "count" ;;
  RET

def put_byteBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("xp" ::= G "ret_alloca" + 0 ;;
    "xp$b" ::= G "ret_alloca$b" ;;
    "xp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "xp" + 0 ;;
    ASSERT (V "xp$b" <=? V "xp" + 0 &&? V "xp" + 0 + 1 <=? V "xp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   (("$a" ::= V "ctx" + 32 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 8 <=? V "ctx$e") ;;
     "fn" ::= A "mem" (V "$a") ;;
     "fn$b" ::= A "mbase" (V "$a") ;;
     "fn$e" ::= A "mend" (V "$a")) ;;
    IF (V "fn" ==? 3) (
      CALL "dst_write" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "xp" + 0, V "xp$b", V "xp$e", 1] ;;
      "w" ::= G "ret_dst_write") (
      STOP)) ;;
   IF (V "w" ==? 1) (
     G "ret_put_byte" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     G "ret_put_byte" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
  G "stk_top" ::= V "$sp"

def put_tagBody : Cmd :=
  CALL "put_byte" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t"] ;;
  WHEN (G "ret_put_byte" !=? 0) (
    G "ret_put_tag" ::= 1 ;;
    RET) ;;
  ("$v" ::= 8 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_put_tag" ::= 0 ;;
  RET

def put_constBody : Cmd :=
  CALL "put_byte" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "t"] ;;
  WHEN (G "ret_put_byte" !=? 0) (
    G "ret_put_const" ::= 1 ;;
    RET) ;;
  ("$v" ::= 6 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_put_const" ::= 0 ;;
  RET

def put_text_hdr0Body : Cmd :=
  WHEN (V "size" <=? 31) (
    CALL "put_const" [V "ctx" + 0, V "ctx$b", V "ctx$e", BV.cast 8 (BV.bor 32 160 (V "size"))] ;;
    G "ret_put_text_hdr0" ::= G "ret_put_const" ;;
    RET) ;;
  ("$v" ::= 5 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_put_text_hdr0" ::= 0 ;;
  RET

def put_text0Body : Cmd :=
  CALL "put_text_hdr0" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "size"] ;;
  WHEN (G "ret_put_text_hdr0" ==? 0) (
    G "ret_put_text0" ::= 0 ;;
    RET) ;;
  WHEN (V "size" ==? 0) (
    G "ret_put_text0" ::= 1 ;;
    RET) ;;
  (("$a" ::= V "ctx" + 32 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 8 <=? V "ctx$e") ;;
    "fn" ::= A "mem" (V "$a") ;;
    "fn$b" ::= A "mbase" (V "$a") ;;
    "fn$e" ::= A "mend" (V "$a")) ;;
   IF (V "fn" ==? 3) (
     CALL "dst_write" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "data" + 0, V "data$b", V "data$e", V "size"] ;;
     "w" ::= G "ret_dst_write") (
     STOP)) ;;
  WHEN (V "w" ==? V "size") (
    G "ret_put_text0" ::= 1 ;;
    RET) ;;
  ("$v" ::= 10 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_put_text0" ::= 0 ;;
  RET

def put_text_hdr1Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("sp" ::= G "ret_alloca" + 0 ;;
    "sp$b" ::= G "ret_alloca$b" ;;
    "sp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "size" ;;
    "$a" ::= V "sp" + 0 ;;
    ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "put_tag" [V "ctx" + 0, V "ctx$b", V "ctx$e", 217] ;;
   WHEN (G "ret_put_tag" ==? 0) (
     G "ret_put_text_hdr1" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   SKIP ;;
   (("$a" ::= V "ctx" + 32 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 8 <=? V "ctx$e") ;;
     "fn" ::= A "mem" (V "$a") ;;
     "fn$b" ::= A "mbase" (V "$a") ;;
     "fn$e" ::= A "mend" (V "$a")) ;;
    IF (V "fn" ==? 3) (
      CALL "dst_write" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "sp" + 0, V "sp$b", V "sp$e", 1] ;;
      "w" ::= G "ret_dst_write") (
      STOP)) ;;
   WHEN (V "w" ==? 1) (
     G "ret_put_text_hdr1" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= 15 ;;
    "$a" ::= V "ctx" + 0 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "ret_put_text_hdr1" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def put_text1Body : Cmd :=
  CALL "put_text_hdr1" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "size"] ;;
  WHEN (G "ret_put_text_hdr1" ==? 0) (
    G "ret_put_text1" ::= 0 ;;
    RET) ;;
  WHEN (V "size" ==? 0) (
    G "ret_put_text1" ::= 1 ;;
    RET) ;;
  (("$a" ::= V "ctx" + 32 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 8 <=? V "ctx$e") ;;
    "fn" ::= A "mem" (V "$a") ;;
    "fn$b" ::= A "mbase" (V "$a") ;;
    "fn$e" ::= A "mend" (V "$a")) ;;
   IF (V "fn" ==? 3) (
     CALL "dst_write" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "data" + 0, V "data$b", V "data$e", V "size"] ;;
     "w" ::= G "ret_dst_write") (
     STOP)) ;;
  WHEN (V "w" ==? V "size") (
    G "ret_put_text1" ::= 1 ;;
    RET) ;;
  ("$v" ::= 10 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_put_text1" ::= 0 ;;
  RET

def put_text_hdr2Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [2] ;;
   ("sp" ::= G "ret_alloca" + 0 ;;
    "sp$b" ::= G "ret_alloca$b" ;;
    "sp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "size" ;;
    "$a" ::= V "sp" + 0 ;;
    ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 2 <=? V "sp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   CALL "put_tag" [V "ctx" + 0, V "ctx$b", V "ctx$e", 218] ;;
   WHEN (G "ret_put_tag" ==? 0) (
     G "ret_put_text_hdr2" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("$a" ::= V "sp" + 0 ;;
     ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 2 <=? V "sp$e") ;;
     "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    CALL "swap16" [V "v"] ;;
    "$v" ::= G "ret_swap16" ;;
    "$a" ::= V "sp" + 0 ;;
    ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 2 <=? V "sp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   (("$a" ::= V "ctx" + 32 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 8 <=? V "ctx$e") ;;
     "fn" ::= A "mem" (V "$a") ;;
     "fn$b" ::= A "mbase" (V "$a") ;;
     "fn$e" ::= A "mend" (V "$a")) ;;
    IF (V "fn" ==? 3) (
      CALL "dst_write" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "sp" + 0, V "sp$b", V "sp$e", 2] ;;
      "w" ::= G "ret_dst_write") (
      STOP)) ;;
   WHEN (V "w" ==? 2) (
     G "ret_put_text_hdr2" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= 15 ;;
    "$a" ::= V "ctx" + 0 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "ret_put_text_hdr2" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def put_text2Body : Cmd :=
  CALL "put_text_hdr2" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "size"] ;;
  WHEN (G "ret_put_text_hdr2" ==? 0) (
    G "ret_put_text2" ::= 0 ;;
    RET) ;;
  WHEN (V "size" ==? 0) (
    G "ret_put_text2" ::= 1 ;;
    RET) ;;
  (("$a" ::= V "ctx" + 32 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 8 <=? V "ctx$e") ;;
    "fn" ::= A "mem" (V "$a") ;;
    "fn$b" ::= A "mbase" (V "$a") ;;
    "fn$e" ::= A "mend" (V "$a")) ;;
   IF (V "fn" ==? 3) (
     CALL "dst_write" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "data" + 0, V "data$b", V "data$e", V "size"] ;;
     "w" ::= G "ret_dst_write") (
     STOP)) ;;
  WHEN (V "w" ==? V "size") (
    G "ret_put_text2" ::= 1 ;;
    RET) ;;
  ("$v" ::= 10 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_put_text2" ::= 0 ;;
  RET

def put_text_hdr4Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("sp" ::= G "ret_alloca" + 0 ;;
    "sp$b" ::= G "ret_alloca$b" ;;
    "sp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "size" ;;
    "$a" ::= V "sp" + 0 ;;
    ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 4 <=? V "sp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "put_tag" [V "ctx" + 0, V "ctx$b", V "ctx$e", 219] ;;
   WHEN (G "ret_put_tag" ==? 0) (
     G "ret_put_text_hdr4" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("$a" ::= V "sp" + 0 ;;
     ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 4 <=? V "sp$e") ;;
     "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    CALL "swap32" [V "v"] ;;
    "$v" ::= G "ret_swap32" ;;
    "$a" ::= V "sp" + 0 ;;
    ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 4 <=? V "sp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   (("$a" ::= V "ctx" + 32 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 8 <=? V "ctx$e") ;;
     "fn" ::= A "mem" (V "$a") ;;
     "fn$b" ::= A "mbase" (V "$a") ;;
     "fn$e" ::= A "mend" (V "$a")) ;;
    IF (V "fn" ==? 3) (
      CALL "dst_write" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "sp" + 0, V "sp$b", V "sp$e", 4] ;;
      "w" ::= G "ret_dst_write") (
      STOP)) ;;
   WHEN (V "w" ==? 4) (
     G "ret_put_text_hdr4" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= 15 ;;
    "$a" ::= V "ctx" + 0 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "ret_put_text_hdr4" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def put_text4Body : Cmd :=
  CALL "put_text_hdr4" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "size"] ;;
  WHEN (G "ret_put_text_hdr4" ==? 0) (
    G "ret_put_text4" ::= 0 ;;
    RET) ;;
  WHEN (V "size" ==? 0) (
    G "ret_put_text4" ::= 1 ;;
    RET) ;;
  (("$a" ::= V "ctx" + 32 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 8 <=? V "ctx$e") ;;
    "fn" ::= A "mem" (V "$a") ;;
    "fn$b" ::= A "mbase" (V "$a") ;;
    "fn$e" ::= A "mend" (V "$a")) ;;
   IF (V "fn" ==? 3) (
     CALL "dst_write" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "data" + 0, V "data$b", V "data$e", V "size"] ;;
     "w" ::= G "ret_dst_write") (
     STOP)) ;;
  WHEN (V "w" ==? V "size") (
    G "ret_put_text4" ::= 1 ;;
    RET) ;;
  ("$v" ::= 10 ;;
   "$a" ::= V "ctx" + 0 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 0 &&? V "ctx" + 0 + 1 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_put_text4" ::= 0 ;;
  RET

def put_textBody : Cmd :=
  WHEN (V "size" <=? 31) (
    CALL "put_text0" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "data" + 0, V "data$b", V "data$e", BV.cast 8 (V "size")] ;;
    G "ret_put_text" ::= G "ret_put_text0" ;;
    RET) ;;
  WHEN (V "size" <=? 255) (
    CALL "put_text1" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "data" + 0, V "data$b", V "data$e", BV.cast 8 (V "size")] ;;
    G "ret_put_text" ::= G "ret_put_text1" ;;
    RET) ;;
  WHEN (V "size" <=? 65535) (
    CALL "put_text2" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "data" + 0, V "data$b", V "data$e", BV.cast 16 (V "size")] ;;
    G "ret_put_text" ::= G "ret_put_text2" ;;
    RET) ;;
  CALL "put_text4" [V "ctx" + 0, V "ctx$b", V "ctx$e", V "data" + 0, V "data$b", V "data$e", BV.cast 32 (V "size")] ;;
  G "ret_put_text" ::= G "ret_put_text4" ;;
  RET

/-- A text item written to an output stream of `cap = 2 * in[0]` bytes: the rest
of the input is the text, its length truncated to 32 bits.
`put_text(ctx, data, size)` writes the smallest header for `size` and the
text through the write callback, which refuses a write past the stream's end.
An empty input stops first. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_host_order" : GVar), ("ret_swap16" : GVar), ("ret_swap32" : GVar), ("ret_dst_write" : GVar), ("h_mb" : GVar), ("h_mb$b" : GVar), ("h_mb$e" : GVar), ("h_ctx" : GVar), ("h_ctx$b" : GVar), ("h_ctx$e" : GVar), ("h_rd" : GVar), ("h_rd$b" : GVar), ("h_rd$e" : GVar), ("h_sk" : GVar), ("h_sk$b" : GVar), ("h_sk$e" : GVar), ("h_wr" : GVar), ("h_wr$b" : GVar), ("h_wr$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("ret_put_byte" : GVar), ("ret_put_tag" : GVar), ("ret_put_const" : GVar), ("ret_put_text_hdr0" : GVar), ("ret_put_text0" : GVar), ("ret_put_text_hdr1" : GVar), ("ret_put_text1" : GVar), ("ret_put_text_hdr2" : GVar), ("ret_put_text2" : GVar), ("ret_put_text_hdr4" : GVar), ("ret_put_text4" : GVar), ("ret_put_text" : GVar), ("h_short" : GVar), ("h_cap" : GVar), ("h_r" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_src" : GVar), ("h_src$b" : GVar), ("h_src$e" : GVar)]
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
    (("dst_write", proc ["ctx", "ctx$b", "ctx$e", "src", "src$b", "src$e", "count"] ["b", "b$b", "b$e", "d", "d$b", "d$e", "sz", "ps", "$a", "$v"] dst_writeBody) : PName × Proc),
    (("put_byte", proc ["ctx", "ctx$b", "ctx$e", "x"] ["xp", "xp$b", "xp$e", "fn", "fn$b", "fn$e", "w", "$a", "$v", "$sp"] put_byteBody) : PName × Proc),
    (("put_tag", proc ["ctx", "ctx$b", "ctx$e", "t"] ["$a", "$v"] put_tagBody) : PName × Proc),
    (("put_const", proc ["ctx", "ctx$b", "ctx$e", "t"] ["$a", "$v"] put_constBody) : PName × Proc),
    (("put_text_hdr0", proc ["ctx", "ctx$b", "ctx$e", "size"] ["$a", "$v"] put_text_hdr0Body) : PName × Proc),
    (("put_text0", proc ["ctx", "ctx$b", "ctx$e", "data", "data$b", "data$e", "size"] ["fn", "fn$b", "fn$e", "w", "$a", "$v"] put_text0Body) : PName × Proc),
    (("put_text_hdr1", proc ["ctx", "ctx$b", "ctx$e", "size"] ["sp", "sp$b", "sp$e", "fn", "fn$b", "fn$e", "w", "v", "$a", "$v", "$sp"] put_text_hdr1Body) : PName × Proc),
    (("put_text1", proc ["ctx", "ctx$b", "ctx$e", "data", "data$b", "data$e", "size"] ["fn", "fn$b", "fn$e", "w", "$a", "$v"] put_text1Body) : PName × Proc),
    (("put_text_hdr2", proc ["ctx", "ctx$b", "ctx$e", "size"] ["sp", "sp$b", "sp$e", "fn", "fn$b", "fn$e", "w", "v", "$a", "$v", "$sp"] put_text_hdr2Body) : PName × Proc),
    (("put_text2", proc ["ctx", "ctx$b", "ctx$e", "data", "data$b", "data$e", "size"] ["fn", "fn$b", "fn$e", "w", "$a", "$v"] put_text2Body) : PName × Proc),
    (("put_text_hdr4", proc ["ctx", "ctx$b", "ctx$e", "size"] ["sp", "sp$b", "sp$e", "fn", "fn$b", "fn$e", "w", "v", "$a", "$v", "$sp"] put_text_hdr4Body) : PName × Proc),
    (("put_text4", proc ["ctx", "ctx$b", "ctx$e", "data", "data$b", "data$e", "size"] ["fn", "fn$b", "fn$e", "w", "$a", "$v"] put_text4Body) : PName × Proc),
    (("put_text", proc ["ctx", "ctx$b", "ctx$e", "data", "data$b", "data$e", "size"] ["$a", "$v"] put_textBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T383
