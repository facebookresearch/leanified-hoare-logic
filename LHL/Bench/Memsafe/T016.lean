/-
  memsafe benchmark `memsafe_016`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T016Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-2-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T016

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
  CALL "galloc" [32] ;;
  (G "unit_sizes" ::= G "ret_galloc" + 0 ;;
   G "unit_sizes$b" ::= G "ret_galloc$b" ;;
   G "unit_sizes$e" ::= G "ret_galloc$e") ;;
  ("$v" ::= 65536 ;;
   "$a" ::= G "unit_sizes" + 0 ;;
   ASSERT (G "unit_sizes$b" <=? G "unit_sizes" + 0 &&? G "unit_sizes" + 0 + 8 <=? G "unit_sizes$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 262144 ;;
   "$a" ::= G "unit_sizes" + 8 ;;
   ASSERT (G "unit_sizes$b" <=? G "unit_sizes" + 8 &&? G "unit_sizes" + 8 + 8 <=? G "unit_sizes$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 1048576 ;;
   "$a" ::= G "unit_sizes" + 16 ;;
   ASSERT (G "unit_sizes$b" <=? G "unit_sizes" + 16 &&? G "unit_sizes" + 16 + 8 <=? G "unit_sizes$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 4194304 ;;
   "$a" ::= G "unit_sizes" + 24 ;;
   ASSERT (G "unit_sizes$b" <=? G "unit_sizes" + 24 &&? G "unit_sizes" + 24 + 8 <=? G "unit_sizes$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  CALL "calloc" [1, 288] ;;
  (G "h_dst" ::= G "ret_calloc" + 0 ;;
   G "h_dst$b" ::= G "ret_calloc$b" ;;
   G "h_dst$e" ::= G "ret_calloc$e") ;;
  ("$v" ::= 100 ;;
   "$a" ::= G "h_dst" + 64 ;;
   ASSERT (G "h_dst$b" <=? G "h_dst" + 64 &&? G "h_dst" + 64 + 4 <=? G "h_dst$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  CALL "read_head" [G "h_dst" + 0, G "h_dst$b", G "h_dst$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
  G "h_r" ::= G "ret_read_head"

def read_headBody : Cmd :=
  ("from" ::= V "src" + 0 ;;
   "from$b" ::= V "src$b" ;;
   "from$e" ::= V "src$e") ;;
  WHEN (V "src_bytes" <? 7) (
    CALL "neg_code" [12] ;;
    G "ret_read_head" ::= G "ret_neg_code" ;;
    RET) ;;
  CALL "memset" [V "ctx" + 32, V "ctx$b", V "ctx$e", 0, 32] ;;
  CALL "get_u32" [V "from" + 0, V "from$b", V "from$e"] ;;
  WHEN (BV.band 32 (G "ret_get_u32") 4294967280 ==? 407710288) (
    ("$v" ::= 1 ;;
     "$a" ::= V "ctx" + 44 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 44 &&? V "ctx" + 44 + 4 <=? V "ctx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    IF (V "src" ==? V "ctx" + 268) (
      ("$v" ::= V "src_bytes" ;;
       "$a" ::= V "ctx" + 104 ;;
       ASSERT (V "ctx$b" <=? V "ctx" + 104 &&? V "ctx" + 104 + 8 <=? V "ctx$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$v" ::= 8 ;;
       "$a" ::= V "ctx" + 112 ;;
       ASSERT (V "ctx$b" <=? V "ctx" + 112 &&? V "ctx" + 112 + 8 <=? V "ctx$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$v" ::= 13 ;;
       "$a" ::= V "ctx" + 68 ;;
       ASSERT (V "ctx$b" <=? V "ctx" + 68 &&? V "ctx" + 68 + 4 <=? V "ctx$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      G "ret_read_head" ::= V "src_bytes" ;;
      RET) (
      ("$v" ::= 12 ;;
       "$a" ::= V "ctx" + 68 ;;
       ASSERT (V "ctx$b" <=? V "ctx" + 68 &&? V "ctx" + 68 + 4 <=? V "ctx$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      G "ret_read_head" ::= 4 ;;
      RET)) ;;
  CALL "get_u32" [V "from" + 0, V "from$b", V "from$e"] ;;
  WHEN (G "ret_get_u32" !=? 407708164) (
    CALL "neg_code" [13] ;;
    G "ret_read_head" ::= G "ret_neg_code" ;;
    RET) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "ctx" + 44 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 44 &&? V "ctx" + 44 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "from" + 4 ;;
   ASSERT (V "from$b" <=? V "from" + 4 &&? V "from" + 4 + 1 <=? V "from$e") ;;
   "opts" ::= A "mem" (V "$a") + 256 * 0) ;;
  "version" ::= BV.band 32 (BV.lshr 32 (V "opts") 6) 3 ;;
  "f_unit_sum" ::= BV.band 32 (BV.lshr 32 (V "opts") 4) 1 ;;
  "f_link" ::= BV.band 32 (BV.lshr 32 (V "opts") 5) 1 ;;
  "f_total" ::= BV.band 32 (BV.lshr 32 (V "opts") 3) 1 ;;
  "f_sum" ::= BV.band 32 (BV.lshr 32 (V "opts") 2) 1 ;;
  "f_ident" ::= BV.band 32 (V "opts") 1 ;;
  WHEN (BV.band 32 (BV.lshr 32 (V "opts") 1) 1 !=? 0) (
    CALL "neg_code" [8] ;;
    G "ret_read_head" ::= G "ret_neg_code" ;;
    RET) ;;
  WHEN (V "version" !=? 1) (
    CALL "neg_code" [6] ;;
    G "ret_read_head" ::= G "ret_neg_code" ;;
    RET) ;;
  "head_len" ::= 7 ;;
  WHEN (V "f_total" !=? 0) ("head_len" ::= V "head_len" + 8) ;;
  WHEN (V "f_ident" !=? 0) ("head_len" ::= V "head_len" + 4) ;;
  WHEN (V "src_bytes" <? V "head_len") (
    WHEN (V "from" !=? V "ctx" + 268) (
      CALL "memcpy" [V "ctx" + 268, V "ctx$b", V "ctx$e", V "from" + 0, V "from$b", V "from$e", V "src_bytes"]) ;;
    ("$v" ::= V "src_bytes" ;;
     "$a" ::= V "ctx" + 104 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 104 &&? V "ctx" + 104 + 8 <=? V "ctx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= V "head_len" ;;
     "$a" ::= V "ctx" + 112 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 112 &&? V "ctx" + 112 + 8 <=? V "ctx$e") ;;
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
     "$a" ::= V "ctx" + 68 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 68 &&? V "ctx" + 68 + 4 <=? V "ctx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_read_head" ::= V "src_bytes" ;;
    RET) ;;
  ("$a" ::= V "from" + 5 ;;
   ASSERT (V "from$b" <=? V "from" + 5 &&? V "from" + 5 + 1 <=? V "from$e") ;;
   "sz_byte" ::= A "mem" (V "$a") + 256 * 0) ;;
  "size_id" ::= BV.band 32 (BV.lshr 32 (V "sz_byte") 4) 7 ;;
  WHEN (BV.band 32 (BV.lshr 32 (V "sz_byte") 7) 1 !=? 0) (
    CALL "neg_code" [8] ;;
    G "ret_read_head" ::= G "ret_neg_code" ;;
    RET) ;;
  WHEN (V "size_id" <? 4) (
    CALL "neg_code" [2] ;;
    G "ret_read_head" ::= G "ret_neg_code" ;;
    RET) ;;
  WHEN (BV.band 32 (BV.lshr 32 (V "sz_byte") 0) 15 !=? 0) (
    CALL "neg_code" [8] ;;
    G "ret_read_head" ::= G "ret_neg_code" ;;
    RET) ;;
  CALL "head_check" [V "from" + 4, V "from$b", V "from$e", V "head_len" - 5] ;;
  "chk" ::= G "ret_head_check" ;;
  ("$a" ::= V "from" + (V "head_len" - 1) ;;
   ASSERT (V "from$b" <=? V "from" + (V "head_len" - 1) &&? V "from" + (V "head_len" - 1) + 1 <=? V "from$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "chk" !=? V "c") (
    CALL "neg_code" [17] ;;
    G "ret_read_head" ::= G "ret_neg_code" ;;
    RET) ;;
  ("$v" ::= V "f_link" ;;
   "$a" ::= V "ctx" + 36 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 36 &&? V "ctx" + 36 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "f_unit_sum" ;;
   "$a" ::= V "ctx" + 60 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 60 &&? V "ctx" + 60 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "f_sum" ;;
   "$a" ::= V "ctx" + 40 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 40 &&? V "ctx" + 40 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "size_id" ;;
   "$a" ::= V "ctx" + 32 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 32 &&? V "ctx" + 32 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  CALL "unit_size" [V "size_id"] ;;
  ("$v" ::= G "ret_unit_size" ;;
   "$a" ::= V "ctx" + 80 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 80 &&? V "ctx" + 80 + 8 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  WHEN (V "f_total" !=? 0) (
    CALL "get_u64" [V "from" + 6, V "from$b", V "from$e"] ;;
    ("$v" ::= G "ret_get_u64" ;;
     "$a" ::= V "ctx" + 48 ;;
     ASSERT (V "ctx$b" <=? V "ctx" + 48 &&? V "ctx" + 48 + 8 <=? V "ctx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "$v" ::= G "ret_get_u64" ;;
    "$a" ::= V "ctx" + 72 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 72 &&? V "ctx" + 72 + 8 <=? V "ctx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  WHEN (V "f_ident" !=? 0) (
    CALL "get_u32" [V "from" + (V "head_len" - 5), V "from$b", V "from$e"] ;;
    "$v" ::= G "ret_get_u32" ;;
    "$a" ::= V "ctx" + 56 ;;
    ASSERT (V "ctx$b" <=? V "ctx" + 56 &&? V "ctx" + 56 + 4 <=? V "ctx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "ctx" + 68 ;;
   ASSERT (V "ctx$b" <=? V "ctx" + 68 &&? V "ctx" + 68 + 4 <=? V "ctx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_read_head" ::= V "head_len" ;;
  RET

def get_u32Body : Cmd :=
  ("$a" ::= V "src" + 0 ;;
   ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "src" + 1 ;;
   ASSERT (V "src$b" <=? V "src" + 1 &&? V "src" + 1 + 1 <=? V "src$e") ;;
   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  "v" ::= BV.add 32 (V "v") (BV.shl 32 (V "b") 8) ;;
  ("$a" ::= V "src" + 2 ;;
   ASSERT (V "src$b" <=? V "src" + 2 &&? V "src" + 2 + 1 <=? V "src$e") ;;
   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  "v" ::= BV.add 32 (V "v") (BV.shl 32 (V "b") 16) ;;
  ("$a" ::= V "src" + 3 ;;
   ASSERT (V "src$b" <=? V "src" + 3 &&? V "src" + 3 + 1 <=? V "src$e") ;;
   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  "v" ::= BV.add 32 (V "v") (BV.shl 32 (V "b") 24) ;;
  G "ret_get_u32" ::= V "v" ;;
  RET

def get_u64Body : Cmd :=
  ("$a" ::= V "src" + 0 ;;
   ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  (("$a" ::= V "src" + 1 ;;
    ASSERT (V "src$b" <=? V "src" + 1 &&? V "src" + 1 + 1 <=? V "src$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "v" ::= BV.add 64 (V "v") (BV.shl 64 (V "b") 8) ;;
   ("$a" ::= V "src" + 2 ;;
    ASSERT (V "src$b" <=? V "src" + 2 &&? V "src" + 2 + 1 <=? V "src$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "v" ::= BV.add 64 (V "v") (BV.shl 64 (V "b") 16) ;;
   ("$a" ::= V "src" + 3 ;;
    ASSERT (V "src$b" <=? V "src" + 3 &&? V "src" + 3 + 1 <=? V "src$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "v" ::= BV.add 64 (V "v") (BV.shl 64 (V "b") 24) ;;
   ("$a" ::= V "src" + 4 ;;
    ASSERT (V "src$b" <=? V "src" + 4 &&? V "src" + 4 + 1 <=? V "src$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "v" ::= BV.add 64 (V "v") (BV.shl 64 (V "b") 32) ;;
   ("$a" ::= V "src" + 5 ;;
    ASSERT (V "src$b" <=? V "src" + 5 &&? V "src" + 5 + 1 <=? V "src$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "v" ::= BV.add 64 (V "v") (BV.shl 64 (V "b") 40) ;;
   ("$a" ::= V "src" + 6 ;;
    ASSERT (V "src$b" <=? V "src" + 6 &&? V "src" + 6 + 1 <=? V "src$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "v" ::= BV.add 64 (V "v") (BV.shl 64 (V "b") 48) ;;
   ("$a" ::= V "src" + 7 ;;
    ASSERT (V "src$b" <=? V "src" + 7 &&? V "src" + 7 + 1 <=? V "src$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "v" ::= BV.add 64 (V "v") (BV.shl 64 (V "b") 56) ;;
   SKIP) ;;
  G "ret_get_u64" ::= V "v" ;;
  RET

def neg_codeBody : Cmd :=
  G "ret_neg_code" ::= BV.sub 64 0 (V "code") ;;
  RET

def unit_sizeBody : Cmd :=
  WHEN (V "size_id" ==? 0) ("size_id" ::= 4) ;;
  WHEN (V "size_id" <? 4 ||? V "size_id" >? 7) (
    CALL "neg_code" [2] ;;
    G "ret_unit_size" ::= G "ret_neg_code" ;;
    RET) ;;
  ("$a" ::= G "unit_sizes" + 8 * (V "size_id" - 4) ;;
   ASSERT (G "unit_sizes$b" <=? G "unit_sizes" + 8 * (V "size_id" - 4) &&? G "unit_sizes" + 8 * (V "size_id" - 4) + 8 <=? G "unit_sizes$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  G "ret_unit_size" ::= V "v" ;;
  RET

def head_checkBody : Cmd :=
  CALL "mix_hash" [V "header" + 0, V "header$b", V "header$e", V "length", 0] ;;
  G "ret_head_check" ::= BV.cast 8 (BV.lshr 32 (G "ret_mix_hash") 8) ;;
  RET

def mix_hashBody : Cmd :=
  CALL "mix_hash_body" [V "input" + 0, V "input$b", V "input$e", V "len", V "seed"] ;;
  G "ret_mix_hash" ::= G "ret_mix_hash_body" ;;
  RET

def mix_hash_bodyBody : Cmd :=
  ("p" ::= V "input" + 0 ;;
   "p$b" ::= V "input$b" ;;
   "p$e" ::= V "input$e") ;;
  ("end_p" ::= V "p" + V "len" ;;
   "end_p$b" ::= V "p$b" ;;
   "end_p$e" ::= V "p$e") ;;
  IF (V "len" >=? 16) (
    ("limit" ::= V "end_p" + -15 ;;
     "limit$b" ::= V "end_p$b" ;;
     "limit$e" ::= V "end_p$e") ;;
    "v1" ::= BV.add 32 (BV.add 32 (V "seed") 2654435761) 2246822519 ;;
    "v2" ::= BV.add 32 (V "seed") 2246822519 ;;
    "v3" ::= BV.add 32 (V "seed") 0 ;;
    "v4" ::= BV.sub 32 (V "seed") 2654435761 ;;
    ("dw" ::= 1 ;;
     WHILE (V "dw" ==? 1 ||? V "p" <? V "limit") (
       "dw" ::= 0 ;;
       (("$a" ::= V "p" + 0 ;;
         ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        CALL "mix_round" [V "v1", V "c"] ;;
        "v1" ::= G "ret_mix_round" ;;
        "p" ::= V "p" + 4 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       (("$a" ::= V "p" + 0 ;;
         ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        CALL "mix_round" [V "v2", V "c"] ;;
        "v2" ::= G "ret_mix_round" ;;
        "p" ::= V "p" + 4 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       (("$a" ::= V "p" + 0 ;;
         ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        CALL "mix_round" [V "v3", V "c"] ;;
        "v3" ::= G "ret_mix_round" ;;
        "p" ::= V "p" + 4 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       ("$a" ::= V "p" + 0 ;;
        ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       CALL "mix_round" [V "v4", V "c"] ;;
       "v4" ::= G "ret_mix_round" ;;
       "p" ::= V "p" + 4 ;;
       "p$b" ::= V "p$b" ;;
       "p$e" ::= V "p$e")) ;;
    "hv" ::= BV.add 32 (BV.add 32 (BV.add 32 (BV.bor 32 (BV.shl 32 (V "v1") 1) (BV.lshr 32 (V "v1") 31)) (BV.bor 32 (BV.shl 32 (V "v2") 7) (BV.lshr 32 (V "v2") 25))) (BV.bor 32 (BV.shl 32 (V "v3") 12) (BV.lshr 32 (V "v3") 20))) (BV.bor 32 (BV.shl 32 (V "v4") 18) (BV.lshr 32 (V "v4") 14))) (
    "hv" ::= BV.add 32 (V "seed") 374761393) ;;
  "hv" ::= BV.add 32 (V "hv") (BV.cast 32 (V "len")) ;;
  CALL "mix_tail" [V "hv", V "p" + 0, V "p$b", V "p$e", BV.band 64 (V "len") 15] ;;
  G "ret_mix_hash_body" ::= G "ret_mix_tail" ;;
  RET

def mix_tailBody : Cmd :=
  ("p" ::= V "ptr" + 0 ;;
   "p$b" ::= V "ptr$b" ;;
   "p$e" ::= V "ptr$e") ;;
  "sw" ::= BV.band 64 (V "len") 15 ;;
  "m" ::= 0 ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 12) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
    ("p" ::= V "p" + 4 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 8) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
    ("p" ::= V "p" + 4 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 4) (
    "m" ::= 1 ;;
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
     ("p" ::= V "p" + 4 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
    CALL "mix_final" [V "hv"] ;;
    G "ret_mix_tail" ::= G "ret_mix_final" ;;
    RET) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 13) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
    ("p" ::= V "p" + 4 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 9) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
    ("p" ::= V "p" + 4 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 5) (
    "m" ::= 1 ;;
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
     ("p" ::= V "p" + 4 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 374761393) ;;
     "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 11) (BV.lshr 32 (V "hv") 21)) 2654435761) ;;
    CALL "mix_final" [V "hv"] ;;
    G "ret_mix_tail" ::= G "ret_mix_final" ;;
    RET) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 14) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
    ("p" ::= V "p" + 4 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 10) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
    ("p" ::= V "p" + 4 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 6) (
    "m" ::= 1 ;;
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
     ("p" ::= V "p" + 4 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 374761393) ;;
     "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 11) (BV.lshr 32 (V "hv") 21)) 2654435761) ;;
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 374761393) ;;
     "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 11) (BV.lshr 32 (V "hv") 21)) 2654435761) ;;
    CALL "mix_final" [V "hv"] ;;
    G "ret_mix_tail" ::= G "ret_mix_final" ;;
    RET) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 15) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
    ("p" ::= V "p" + 4 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 11) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
    ("p" ::= V "p" + 4 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 7) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 4 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 3266489917) ;;
    ("p" ::= V "p" + 4 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 17) (BV.lshr 32 (V "hv") 15)) 668265263) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 3) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("p" ::= V "p" + 1 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 374761393) ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 11) (BV.lshr 32 (V "hv") 21)) 2654435761) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 2) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("p" ::= V "p" + 1 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 374761393) ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 11) (BV.lshr 32 (V "hv") 21)) 2654435761) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 1) (
    "m" ::= 1 ;;
    ("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("p" ::= V "p" + 1 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    "hv" ::= BV.add 32 (V "hv") (BV.mul 32 (V "c") 374761393) ;;
    "hv" ::= BV.mul 32 (BV.bor 32 (BV.shl 32 (V "hv") 11) (BV.lshr 32 (V "hv") 21)) 2654435761) ;;
  WHEN (V "m" ==? 1 ||? V "sw" ==? 0) (
    "m" ::= 1 ;;
    CALL "mix_final" [V "hv"] ;;
    G "ret_mix_tail" ::= G "ret_mix_final" ;;
    RET) ;;
  G "ret_mix_tail" ::= V "hv" ;;
  RET

def mix_roundBody : Cmd :=
  "seed" ::= BV.add 32 (V "seed") (BV.mul 32 (V "input") 2246822519) ;;
  "seed" ::= BV.bor 32 (BV.shl 32 (V "seed") 13) (BV.lshr 32 (V "seed") 19) ;;
  "seed" ::= BV.mul 32 (V "seed") 2654435761 ;;
  G "ret_mix_round" ::= V "seed" ;;
  RET

def mix_finalBody : Cmd :=
  "hv" ::= BV.xor 32 (V "hv") (BV.lshr 32 (V "hv") 15) ;;
  "hv" ::= BV.mul 32 (V "hv") 2246822519 ;;
  "hv" ::= BV.xor 32 (V "hv") (BV.lshr 32 (V "hv") 13) ;;
  "hv" ::= BV.mul 32 (V "hv") 3266489917 ;;
  "hv" ::= BV.xor 32 (V "hv") (BV.lshr 32 (V "hv") 16) ;;
  G "ret_mix_final" ::= V "hv" ;;
  RET

/-- A parser of a container header with a checksum, on a fresh decoding context.
The harness: `harnessHead`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_mix_round" : GVar), ("ret_mix_final" : GVar), ("ret_mix_tail" : GVar), ("ret_mix_hash_body" : GVar), ("ret_mix_hash" : GVar), ("ret_get_u32" : GVar), ("ret_get_u64" : GVar), ("ret_neg_code" : GVar), ("ret_unit_size" : GVar), ("ret_head_check" : GVar), ("ret_read_head" : GVar), ("h_r" : GVar), ("unit_sizes" : GVar), ("unit_sizes$b" : GVar), ("unit_sizes$e" : GVar), ("h_dst" : GVar), ("h_dst$b" : GVar), ("h_dst$e" : GVar)]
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
    (("read_head", proc ["ctx", "ctx$b", "ctx$e", "src", "src$b", "src$e", "src_bytes"] [("from" : Var), ("from$b" : Var), ("from$e" : Var), ("f_link" : Var), ("f_unit_sum" : Var), ("f_total" : Var), ("f_sum" : Var), ("f_ident" : Var), ("size_id" : Var), ("head_len" : Var), ("opts" : Var), ("version" : Var), ("sz_byte" : Var), ("chk" : Var), ("c" : Var), ("v" : Var), ("$a" : Var), ("$v" : Var)] read_headBody) : PName × Proc),
    (("get_u32", proc ["src", "src$b", "src$e"] ["v", "b", "$a", "$v"] get_u32Body) : PName × Proc),
    (("get_u64", proc ["src", "src$b", "src$e"] ["v", "b", "$a", "$v"] get_u64Body) : PName × Proc),
    (("neg_code", proc ["code"] ["$a", "$v"] neg_codeBody) : PName × Proc),
    (("unit_size", proc ["size_id"] ["v", "$a", "$v"] unit_sizeBody) : PName × Proc),
    (("head_check", proc ["header", "header$b", "header$e", "length"] ["$a", "$v"] head_checkBody) : PName × Proc),
    (("mix_hash", proc ["input", "input$b", "input$e", "len", "seed"] ["$a", "$v"] mix_hashBody) : PName × Proc),
    (("mix_hash_body", proc ["input", "input$b", "input$e", "len", "seed"] [("p" : Var), ("p$b" : Var), ("p$e" : Var), ("end_p" : Var), ("end_p$b" : Var), ("end_p$e" : Var), ("limit" : Var), ("limit$b" : Var), ("limit$e" : Var), ("hv" : Var), ("v1" : Var), ("v2" : Var), ("v3" : Var), ("v4" : Var), ("c" : Var), ("dw" : Var), ("$a" : Var), ("$v" : Var)] mix_hash_bodyBody) : PName × Proc),
    (("mix_tail", proc ["hv", "ptr", "ptr$b", "ptr$e", "len"] ["p", "p$b", "p$e", "c", "m", "sw", "$a", "$v"] mix_tailBody) : PName × Proc),
    (("mix_round", proc ["seed", "input"] ["$a", "$v"] mix_roundBody) : PName × Proc),
    (("mix_final", proc ["hv"] ["$a", "$v"] mix_finalBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T016
