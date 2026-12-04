/-
  memsafe benchmark `memsafe_471`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T471Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T471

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
  (CALL "galloc" [200] ;;
   (G "g_duo" ::= G "ret_galloc" + 0 ;;
    G "g_duo$b" ::= G "ret_galloc$b" ;;
    G "g_duo$e" ::= G "ret_galloc$e") ;;
   G "g_ti" ::= 0 ;;
   WHILE (G "g_ti" <? 100) (
     ("$v" ::= 48 + G "g_ti" / 10 ;;
      "$a" ::= G "g_duo" + 2 * G "g_ti" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * G "g_ti" &&? G "g_duo" + 2 * G "g_ti" + 1 <=? G "g_duo$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("$v" ::= 48 + G "g_ti" % 10 ;;
      "$a" ::= G "g_duo" + (2 * G "g_ti" + 1) ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + (2 * G "g_ti" + 1) &&? G "g_duo" + (2 * G "g_ti" + 1) + 1 <=? G "g_duo$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     G "g_ti" ::= G "g_ti" + 1)) ;;
  IF (G "$n" <? 9) (
    G "h_kind" ::= 0) (
    G "h_kind" ::= 1 ;;
    CALL "malloc" [16] ;;
    (G "h_val" ::= G "ret_malloc" + 0 ;;
     G "h_val$b" ::= G "ret_malloc$b" ;;
     G "h_val$e" ::= G "ret_malloc$e") ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (BV.band 8 (G "h_b") 1 !=? 0) (
      "$v" ::= 12 ;;
      "$a" ::= G "h_val" + 0 ;;
      ASSERT (G "h_val$b" <=? G "h_val" + 0 &&? G "h_val" + 0 + 8 <=? G "h_val$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) (
      "$v" ::= 4 ;;
      "$a" ::= G "h_val" + 0 ;;
      ASSERT (G "h_val$b" <=? G "h_val" + 0 &&? G "h_val" + 0 + 8 <=? G "h_val$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
    CALL "load_le" [G "$in" + 1, G "$in$b", G "$in$e"] ;;
    ("$v" ::= G "ret_load_le" ;;
     "$a" ::= G "h_val" + 8 ;;
     ASSERT (G "h_val$b" <=? G "h_val" + 8 &&? G "h_val" + 8 + 8 <=? G "h_val$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    CALL "malloc" [32] ;;
    (G "h_out" ::= G "ret_malloc" + 0 ;;
     G "h_out$b" ::= G "ret_malloc$b" ;;
     G "h_out$e" ::= G "ret_malloc$e") ;;
    CALL "put_number" [G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_val" + 0, G "h_val$b", G "h_val$e", 0] ;;
    G "h_len" ::= G "ret_put_number" - G "h_out")

def load_leBody : Cmd :=
  "v" ::= 0 ;;
  "k" ::= 7 ;;
  WHILE (V "k" >=? 0) (
    ("$a" ::= V "p" + V "k" ;;
     ASSERT (V "p$b" <=? V "p" + V "k" &&? V "p" + V "k" + 1 <=? V "p$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    "v" ::= BV.bor 64 (BV.shl 64 (V "v") 8) (V "b") ;;
    "k" ::= V "k" - 1) ;;
  G "ret_load_le" ::= V "v" ;;
  RET

def dig8Body : Cmd :=
  ("q4h" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 109951163) 40) ;;
   "q4l" ::= BV.sub 32 (V "v") (BV.mul 32 (V "q4h") 10000) ;;
   "aa" ::= BV.lshr 32 (BV.mul 32 (V "q4h") 5243) 19 ;;
   "cc" ::= BV.lshr 32 (BV.mul 32 (V "q4l") 5243) 19 ;;
   "bb" ::= BV.sub 32 (V "q4h") (BV.mul 32 (V "aa") 100) ;;
   "dd" ::= BV.sub 32 (V "q4l") (BV.mul 32 (V "cc") 100)) ;;
  (("$a" ::= G "g_duo" + 2 * V "aa" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "aa" &&? G "g_duo" + 2 * V "aa" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  (("$a" ::= G "g_duo" + 2 * V "bb" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 2 ;;
   ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  (("$a" ::= G "g_duo" + 2 * V "cc" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 4 ;;
   ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  (("$a" ::= G "g_duo" + 2 * V "dd" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "dd" &&? G "g_duo" + 2 * V "dd" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 6 ;;
   ASSERT (V "buf$b" <=? V "buf" + 6 &&? V "buf" + 6 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("buf" ::= V "buf" + 8 ;;
   "buf$b" ::= V "buf$b" ;;
   "buf$e" ::= V "buf$e") ;;
  (G "ret_dig8" ::= V "buf" + 0 ;;
   G "ret_dig8$b" ::= V "buf$b" ;;
   G "ret_dig8$e" ::= V "buf$e") ;;
  RET

def dig4Body : Cmd :=
  "aa" ::= BV.lshr 32 (BV.mul 32 (V "v") 5243) 19 ;;
  "bb" ::= BV.sub 32 (V "v") (BV.mul 32 (V "aa") 100) ;;
  (("$a" ::= G "g_duo" + 2 * V "aa" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "aa" &&? G "g_duo" + 2 * V "aa" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  (("$a" ::= G "g_duo" + 2 * V "bb" ;;
    ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "$v" ::= V "y" ;;
   "$a" ::= V "buf" + 2 ;;
   ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("buf" ::= V "buf" + 4 ;;
   "buf$b" ::= V "buf$b" ;;
   "buf$e" ::= V "buf$e") ;;
  (G "ret_dig4" ::= V "buf" + 0 ;;
   G "ret_dig4$b" ::= V "buf$b" ;;
   G "ret_dig4$e" ::= V "buf$e") ;;
  RET

def dig_upto8Body : Cmd :=
  IF (V "v" <? 100) (
    "lz" ::= 0 ;;
    WHEN (V "v" <? 10) ("lz" ::= 1) ;;
    ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "v") 2) (V "lz") ;;
     ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "v") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "v") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= V "y" ;;
     "$a" ::= V "buf" + 0 ;;
     ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("buf" ::= V "buf" + -V "lz" ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    ("buf" ::= V "buf" + 2 ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (G "ret_dig_upto8" ::= V "buf" + 0 ;;
     G "ret_dig_upto8$b" ::= V "buf$b" ;;
     G "ret_dig_upto8$e" ::= V "buf$e") ;;
    RET) (
    IF (V "v" <? 10000) (
      "aa" ::= BV.lshr 32 (BV.mul 32 (V "v") 5243) 19 ;;
      "bb" ::= BV.sub 32 (V "v") (BV.mul 32 (V "aa") 100) ;;
      (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
       ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
        ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       ("$v" ::= V "y" ;;
        "$a" ::= V "buf" + 0 ;;
        ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        SKIP) ;;
       "buf" ::= V "buf" + -V "lz" ;;
       "buf$b" ::= V "buf$b" ;;
       "buf$e" ::= V "buf$e") ;;
      (("$a" ::= G "g_duo" + 2 * V "bb" ;;
        ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       "$v" ::= V "y" ;;
       "$a" ::= V "buf" + 2 ;;
       ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("buf" ::= V "buf" + 4 ;;
       "buf$b" ::= V "buf$b" ;;
       "buf$e" ::= V "buf$e") ;;
      (G "ret_dig_upto8" ::= V "buf" + 0 ;;
       G "ret_dig_upto8$b" ::= V "buf$b" ;;
       G "ret_dig_upto8$e" ::= V "buf$e") ;;
      RET) (
      IF (V "v" <? 1000000) (
        ("aa" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 429497) 32) ;;
         "q4m" ::= BV.sub 32 (V "v") (BV.mul 32 (V "aa") 10000) ;;
         "bb" ::= BV.lshr 32 (BV.mul 32 (V "q4m") 5243) 19 ;;
         "cc" ::= BV.sub 32 (V "q4m") (BV.mul 32 (V "bb") 100)) ;;
        (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
         ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         ("$v" ::= V "y" ;;
          "$a" ::= V "buf" + 0 ;;
          ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          SKIP) ;;
         "buf" ::= V "buf" + -V "lz" ;;
         "buf$b" ::= V "buf$b" ;;
         "buf$e" ::= V "buf$e") ;;
        (("$a" ::= G "g_duo" + 2 * V "bb" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 2 ;;
         ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        (("$a" ::= G "g_duo" + 2 * V "cc" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 4 ;;
         ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("buf" ::= V "buf" + 6 ;;
         "buf$b" ::= V "buf$b" ;;
         "buf$e" ::= V "buf$e") ;;
        (G "ret_dig_upto8" ::= V "buf" + 0 ;;
         G "ret_dig_upto8$b" ::= V "buf$b" ;;
         G "ret_dig_upto8$e" ::= V "buf$e") ;;
        RET) (
        ("q4h" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 109951163) 40) ;;
         "q4l" ::= BV.sub 32 (V "v") (BV.mul 32 (V "q4h") 10000) ;;
         "aa" ::= BV.lshr 32 (BV.mul 32 (V "q4h") 5243) 19 ;;
         "cc" ::= BV.lshr 32 (BV.mul 32 (V "q4l") 5243) 19 ;;
         "bb" ::= BV.sub 32 (V "q4h") (BV.mul 32 (V "aa") 100) ;;
         "dd" ::= BV.sub 32 (V "q4l") (BV.mul 32 (V "cc") 100)) ;;
        (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
         ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         ("$v" ::= V "y" ;;
          "$a" ::= V "buf" + 0 ;;
          ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          SKIP) ;;
         "buf" ::= V "buf" + -V "lz" ;;
         "buf$b" ::= V "buf$b" ;;
         "buf$e" ::= V "buf$e") ;;
        (("$a" ::= G "g_duo" + 2 * V "bb" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 2 ;;
         ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        (("$a" ::= G "g_duo" + 2 * V "cc" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 4 ;;
         ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        (("$a" ::= G "g_duo" + 2 * V "dd" ;;
          ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "dd" &&? G "g_duo" + 2 * V "dd" + 2 <=? G "g_duo$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
         "$v" ::= V "y" ;;
         "$a" ::= V "buf" + 6 ;;
         ASSERT (V "buf$b" <=? V "buf" + 6 &&? V "buf" + 6 + 2 <=? V "buf$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        ("buf" ::= V "buf" + 8 ;;
         "buf$b" ::= V "buf$b" ;;
         "buf$e" ::= V "buf$e") ;;
        (G "ret_dig_upto8" ::= V "buf" + 0 ;;
         G "ret_dig_upto8$b" ::= V "buf$b" ;;
         G "ret_dig_upto8$e" ::= V "buf$e") ;;
        RET)))

def dig5to8Body : Cmd :=
  IF (V "v" <? 1000000) (
    ("aa" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 429497) 32) ;;
     "q4m" ::= BV.sub 32 (V "v") (BV.mul 32 (V "aa") 10000) ;;
     "bb" ::= BV.lshr 32 (BV.mul 32 (V "q4m") 5243) 19 ;;
     "cc" ::= BV.sub 32 (V "q4m") (BV.mul 32 (V "bb") 100)) ;;
    (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
     ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("$v" ::= V "y" ;;
      "$a" ::= V "buf" + 0 ;;
      ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "buf" ::= V "buf" + -V "lz" ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (("$a" ::= G "g_duo" + 2 * V "bb" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 2 ;;
     ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    (("$a" ::= G "g_duo" + 2 * V "cc" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 4 ;;
     ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("buf" ::= V "buf" + 6 ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (G "ret_dig5to8" ::= V "buf" + 0 ;;
     G "ret_dig5to8$b" ::= V "buf$b" ;;
     G "ret_dig5to8$e" ::= V "buf$e") ;;
    RET) (
    ("q4h" ::= BV.cast 32 (BV.lshr 64 (BV.mul 64 (V "v") 109951163) 40) ;;
     "q4l" ::= BV.sub 32 (V "v") (BV.mul 32 (V "q4h") 10000) ;;
     "aa" ::= BV.lshr 32 (BV.mul 32 (V "q4h") 5243) 19 ;;
     "cc" ::= BV.lshr 32 (BV.mul 32 (V "q4l") 5243) 19 ;;
     "bb" ::= BV.sub 32 (V "q4h") (BV.mul 32 (V "aa") 100) ;;
     "dd" ::= BV.sub 32 (V "q4l") (BV.mul 32 (V "cc") 100)) ;;
    (IF (V "aa" <? 10) ("lz" ::= 1) ("lz" ::= 0) ;;
     ("$a" ::= G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") &&? G "g_duo" + BV.add 32 (BV.mul 32 (V "aa") 2) (V "lz") + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("$v" ::= V "y" ;;
      "$a" ::= V "buf" + 0 ;;
      ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 2 <=? V "buf$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "buf" ::= V "buf" + -V "lz" ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (("$a" ::= G "g_duo" + 2 * V "bb" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "bb" &&? G "g_duo" + 2 * V "bb" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 2 ;;
     ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    (("$a" ::= G "g_duo" + 2 * V "cc" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "cc" &&? G "g_duo" + 2 * V "cc" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 4 ;;
     ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    (("$a" ::= G "g_duo" + 2 * V "dd" ;;
      ASSERT (G "g_duo$b" <=? G "g_duo" + 2 * V "dd" &&? G "g_duo" + 2 * V "dd" + 2 <=? G "g_duo$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "$v" ::= V "y" ;;
     "$a" ::= V "buf" + 6 ;;
     ASSERT (V "buf$b" <=? V "buf" + 6 &&? V "buf" + 6 + 2 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("buf" ::= V "buf" + 8 ;;
     "buf$b" ::= V "buf$b" ;;
     "buf$e" ::= V "buf$e") ;;
    (G "ret_dig5to8" ::= V "buf" + 0 ;;
     G "ret_dig5to8$b" ::= V "buf$b" ;;
     G "ret_dig5to8$e" ::= V "buf$e") ;;
    RET)

def put_u64Body : Cmd :=
  IF (V "v" <? 100000000) (
    CALL "dig_upto8" [BV.cast 32 (V "v"), V "buf" + 0, V "buf$b", V "buf$e"] ;;
    (G "ret_put_u64" ::= G "ret_dig_upto8" + 0 ;;
     G "ret_put_u64$b" ::= G "ret_dig_upto8$b" ;;
     G "ret_put_u64$e" ::= G "ret_dig_upto8$e") ;;
    RET) (
    IF (V "v" <? 10000000000000000) (
      "hgh" ::= BV.udiv 64 (V "v") 100000000 ;;
      "low" ::= BV.cast 32 (BV.sub 64 (V "v") (BV.mul 64 (V "hgh") 100000000)) ;;
      CALL "dig_upto8" [BV.cast 32 (V "hgh"), V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig_upto8" + 0 ;;
       "buf$b" ::= G "ret_dig_upto8$b" ;;
       "buf$e" ::= G "ret_dig_upto8$e") ;;
      CALL "dig8" [V "low", V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig8" + 0 ;;
       "buf$b" ::= G "ret_dig8$b" ;;
       "buf$e" ::= G "ret_dig8$e") ;;
      (G "ret_put_u64" ::= V "buf" + 0 ;;
       G "ret_put_u64$b" ::= V "buf$b" ;;
       G "ret_put_u64$e" ::= V "buf$e") ;;
      RET) (
      "t" ::= BV.udiv 64 (V "v") 100000000 ;;
      "low" ::= BV.cast 32 (BV.sub 64 (V "v") (BV.mul 64 (V "t") 100000000)) ;;
      "hgh" ::= BV.cast 32 (BV.udiv 64 (V "t") 10000) ;;
      "mid" ::= BV.cast 32 (BV.sub 64 (V "t") (BV.mul 64 (V "hgh") 10000)) ;;
      CALL "dig5to8" [BV.cast 32 (V "hgh"), V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig5to8" + 0 ;;
       "buf$b" ::= G "ret_dig5to8$b" ;;
       "buf$e" ::= G "ret_dig5to8$e") ;;
      CALL "dig4" [V "mid", V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig4" + 0 ;;
       "buf$b" ::= G "ret_dig4$b" ;;
       "buf$e" ::= G "ret_dig4$e") ;;
      CALL "dig8" [V "low", V "buf" + 0, V "buf$b", V "buf$e"] ;;
      ("buf" ::= G "ret_dig8" + 0 ;;
       "buf$b" ::= G "ret_dig8$b" ;;
       "buf$e" ::= G "ret_dig8$e") ;;
      (G "ret_put_u64" ::= V "buf" + 0 ;;
       G "ret_put_u64$b" ::= V "buf$b" ;;
       G "ret_put_u64$e" ::= V "buf$e") ;;
      RET))

def put_numberBody : Cmd :=
  ("$a" ::= V "val" + 0 ;;
   ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  IF (BV.band 64 (V "t") 16 !=? 0) (
    STOP) (
    ("$a" ::= V "val" + 8 ;;
     ASSERT (V "val$b" <=? V "val" + 8 &&? V "val" + 8 + 8 <=? V "val$e") ;;
     "pos" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "neg" ::= BV.add 64 (BV.compl 64 (V "pos")) 1 ;;
    ("$a" ::= V "val" + 0 ;;
     ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 8 <=? V "val$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    IF (BV.band 64 (V "t") 8 !=? 0 &&? V "pos" >=? 9223372036854775808) (
      "sgn" ::= 1) (
      "sgn" ::= 0) ;;
    ("$v" ::= 45 ;;
     "$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    IF (V "sgn" !=? 0) (
      CALL "put_u64" [V "neg", V "cur" + V "sgn", V "cur$b", V "cur$e"]) (
      CALL "put_u64" [V "pos", V "cur" + V "sgn", V "cur$b", V "cur$e"]) ;;
    (G "ret_put_number" ::= G "ret_put_u64" + 0 ;;
     G "ret_put_number$b" ::= G "ret_put_u64$b" ;;
     G "ret_put_number$e" ::= G "ret_put_u64$e") ;;
    RET)

/-- `put_number` of the library code on an integer value built from the input
(signed when the first byte is odd, payload the next 8 bytes, little-endian)
into a 32-byte buffer from `malloc`, what the writers reserve for a number. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("g_ti" : GVar), ("g_esc_d" : GVar), ("g_esc_d$b" : GVar), ("g_esc_d$e" : GVar), ("g_esc_ds" : GVar), ("g_esc_ds$b" : GVar), ("g_esc_ds$e" : GVar), ("g_esc_u" : GVar), ("g_esc_u$b" : GVar), ("g_esc_u$e" : GVar), ("g_esc_us" : GVar), ("g_esc_us$b" : GVar), ("g_esc_us$e" : GVar), ("g_hexpair" : GVar), ("g_hexpair$b" : GVar), ("g_hexpair$e" : GVar), ("g_short_esc" : GVar), ("g_short_esc$b" : GVar), ("g_short_esc$e" : GVar), ("g_duo" : GVar), ("g_duo$b" : GVar), ("g_duo$e" : GVar), ("g_wmsgs" : GVar), ("g_wmsgs$b" : GVar), ("g_wmsgs$e" : GVar), ("ret_esc_for" : GVar), ("ret_esc_for$b" : GVar), ("ret_esc_for$e" : GVar), ("ret_put_quoted" : GVar), ("ret_put_quoted$b" : GVar), ("ret_put_quoted$e" : GVar), ("ret_dig8" : GVar), ("ret_dig8$b" : GVar), ("ret_dig8$e" : GVar), ("ret_dig4" : GVar), ("ret_dig4$b" : GVar), ("ret_dig4$e" : GVar), ("ret_dig_upto8" : GVar), ("ret_dig_upto8$b" : GVar), ("ret_dig_upto8$e" : GVar), ("ret_dig5to8" : GVar), ("ret_dig5to8$b" : GVar), ("ret_dig5to8$e" : GVar), ("ret_put_u64" : GVar), ("ret_put_u64$b" : GVar), ("ret_put_u64$e" : GVar), ("ret_put_number" : GVar), ("ret_put_number$b" : GVar), ("ret_put_number$e" : GVar), ("ret_put_null" : GVar), ("ret_put_null$b" : GVar), ("ret_put_null$e" : GVar), ("ret_put_bool" : GVar), ("ret_put_bool$b" : GVar), ("ret_put_bool$e" : GVar), ("ret_write_one" : GVar), ("ret_write_one$b" : GVar), ("ret_write_one$e" : GVar), ("ret_write_doc_flat" : GVar), ("ret_write_doc_flat$b" : GVar), ("ret_write_doc_flat$e" : GVar), ("ret_write_any" : GVar), ("ret_write_any$b" : GVar), ("ret_write_any$e" : GVar), ("ret_ceil_to" : GVar), ("ret_well_formed" : GVar), ("ret_load_le" : GVar), ("h_kind" : GVar), ("h_b" : GVar), ("h_len" : GVar), ("h_val" : GVar), ("h_val$b" : GVar), ("h_val$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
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
    (("load_le", proc ["p", "p$b", "p$e"] ["v", "k", "b", "$a", "$v"] load_leBody) : PName × Proc),
    (("dig8", proc ["v", "buf", "buf$b", "buf$e"] ["aa", "bb", "cc", "dd", "q4h", "q4m", "q4l", "lz", "y", "$a", "$v"] dig8Body) : PName × Proc),
    (("dig4", proc ["v", "buf", "buf$b", "buf$e"] ["aa", "bb", "cc", "dd", "q4h", "q4m", "q4l", "lz", "y", "$a", "$v"] dig4Body) : PName × Proc),
    (("dig_upto8", proc ["v", "buf", "buf$b", "buf$e"] ["aa", "bb", "cc", "dd", "q4h", "q4m", "q4l", "lz", "y", "$a", "$v"] dig_upto8Body) : PName × Proc),
    (("dig5to8", proc ["v", "buf", "buf$b", "buf$e"] ["aa", "bb", "cc", "dd", "q4h", "q4m", "q4l", "lz", "y", "$a", "$v"] dig5to8Body) : PName × Proc),
    (("put_u64", proc ["v", "buf", "buf$b", "buf$e"] ["t", "hgh", "mid", "low", "$a", "$v"] put_u64Body) : PName × Proc),
    (("put_number", proc ["cur", "cur$b", "cur$e", "val", "val$b", "val$e", "flg"] ["t", "pos", "neg", "sgn", "$a", "$v"] put_numberBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T471
