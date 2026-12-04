/-
  memsafe benchmark `memsafe_195`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T195Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T195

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
  (CALL "galloc" [40] ;;
   (G "g_pool" ::= G "ret_galloc" + 0 ;;
    G "g_pool$b" ::= G "ret_galloc$b" ;;
    G "g_pool$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_pool" + 8 ;;
    ASSERT (G "g_pool$b" <=? G "g_pool" + 8 &&? G "g_pool" + 8 + 8 <=? G "g_pool$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_pool" + (8 + 8) ;;
    ASSERT (G "g_pool$b" <=? G "g_pool" + (8 + 8) &&? G "g_pool" + (8 + 8) + 8 <=? G "g_pool$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_pool" + (8 + 16) ;;
    ASSERT (G "g_pool$b" <=? G "g_pool" + (8 + 16) &&? G "g_pool" + (8 + 16) + 8 <=? G "g_pool$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   "$v" ::= 4 ;;
   "$a" ::= G "g_pool" + (8 + 24) ;;
   ASSERT (G "g_pool$b" <=? G "g_pool" + (8 + 24) &&? G "g_pool" + (8 + 24) + 8 <=? G "g_pool$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  CALL "malloc" [24] ;;
  (G "h_frame" ::= G "ret_malloc" + 0 ;;
   G "h_frame$b" ::= G "ret_malloc$b" ;;
   G "h_frame$e" ::= G "ret_malloc$e") ;;
  CALL "malloc" [16] ;;
  (G "h_lst" ::= G "ret_malloc" + 0 ;;
   G "h_lst$b" ::= G "ret_malloc$b" ;;
   G "h_lst$e" ::= G "ret_malloc$e") ;;
  ("$v" ::= G "h_lst" ;;
   "$a" ::= G "h_frame" + 16 ;;
   ASSERT (G "h_frame$b" <=? G "h_frame" + 16 &&? G "h_frame" + 16 + 8 <=? G "h_frame$e") ;;
   "mbase"⟦V "$a"⟧ ::= G "h_lst$b" ;;
   "mend"⟦V "$a"⟧ ::= G "h_lst$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  CALL "pool_default" [] ;;
  CALL "list_entries" [G "h_frame" + 0, G "h_frame$b", G "h_frame$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n", G "ret_pool_default" + 0, G "ret_pool_default$b", G "ret_pool_default$e"] ;;
  G "h_rv" ::= G "ret_list_entries"

def list_entriesBody : Cmd :=
  ("$a" ::= V "frame" + 16 ;;
   ASSERT (V "frame$b" <=? V "frame" + 16 &&? V "frame" + 16 + 8 <=? V "frame$e") ;;
   "lst" ::= A "mem" (V "$a") ;;
   "lst$b" ::= A "mbase" (V "$a") ;;
   "lst$e" ::= A "mend" (V "$a")) ;;
  ("p" ::= V "pl" + 0 ;;
   "p$b" ::= V "pl$b" ;;
   "p$e" ::= V "pl$e") ;;
  ("end" ::= V "pl" + 0 ;;
   "end$b" ::= V "pl$b" ;;
   "end$e" ::= V "pl$e") ;;
  WHEN (V "pl_n" !=? 0) (
    "end" ::= V "end" + V "pl_n" ;;
    "end$b" ::= V "end$b" ;;
    "end$e" ::= V "end$e") ;;
  "cnt" ::= 0 ;;
  "total" ::= 0 ;;
  WHILE (V "p" !=? V "end") (
    WHEN (V "end" - V "p" <? 2) (
      G "ret_list_entries" ::= -522 ;;
      RET) ;;
    CALL "load_be16" [V "p" + 0, V "p$b", V "p$e"] ;;
    "elen" ::= G "ret_load_be16" ;;
    ("p" ::= V "p" + 2 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    WHEN (V "elen" !=? 0) (
      WHEN (V "end" - V "p" <? V "elen") (
        G "ret_list_entries" ::= -522 ;;
        RET) ;;
      ("p" ::= V "p" + V "elen" ;;
       "p$b" ::= V "p$b" ;;
       "p$e" ::= V "p$e") ;;
      "total" ::= BV.add 64 (V "total") (V "elen" + 1) ;;
      "cnt" ::= BV.add 64 (V "cnt") 1)) ;;
  WHEN (V "cnt" ==? 0) (
    ("$v" ::= 0 ;;
     "$a" ::= V "lst" + 0 ;;
     ASSERT (V "lst$b" <=? V "lst" + 0 &&? V "lst" + 0 + 8 <=? V "lst$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("none" ::= 0 ;;
     "none$b" ::= 0 ;;
     "none$e" ::= 0) ;;
    ("$v" ::= V "none" ;;
     "$a" ::= V "lst" + 8 ;;
     ASSERT (V "lst$b" <=? V "lst" + 8 &&? V "lst" + 8 + 8 <=? V "lst$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "none$b" ;;
     "mend"⟦V "$a"⟧ ::= V "none$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_list_entries" ::= 0 ;;
    RET) ;;
  "total" ::= BV.add 64 (V "total") (BV.mul 64 (V "cnt") 16) ;;
  CALL "pool_alloc" [V "pool" + 0, V "pool$b", V "pool$e", V "total"] ;;
  ("ov" ::= G "ret_pool_alloc" + 0 ;;
   "ov$b" ::= G "ret_pool_alloc$b" ;;
   "ov$e" ::= G "ret_pool_alloc$e") ;;
  WHEN (V "ov" ==? 0) (
    G "ret_list_entries" ::= -901 ;;
    RET) ;;
  ("$v" ::= V "cnt" ;;
   "$a" ::= V "lst" + 0 ;;
   ASSERT (V "lst$b" <=? V "lst" + 0 &&? V "lst" + 0 + 8 <=? V "lst$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "ov" ;;
   "$a" ::= V "lst" + 8 ;;
   ASSERT (V "lst$b" <=? V "lst" + 8 &&? V "lst" + 8 + 8 <=? V "lst$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "ov$b" ;;
   "mend"⟦V "$a"⟧ ::= V "ov$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("out" ::= V "ov" + V "cnt" * 16 ;;
   "out$b" ::= V "ov$b" ;;
   "out$e" ::= V "ov$e") ;;
  ("p" ::= V "pl" + 0 ;;
   "p$b" ::= V "pl$b" ;;
   "p$e" ::= V "pl$e") ;;
  WHILE (V "p" !=? V "end") (
    CALL "load_be16" [V "p" + 0, V "p$b", V "p$e"] ;;
    "elen" ::= G "ret_load_be16" ;;
    ("p" ::= V "p" + 2 ;;
     "p$b" ::= V "p$b" ;;
     "p$e" ::= V "p$e") ;;
    WHEN (V "elen" !=? 0) (
      ("$v" ::= V "out" ;;
       "$a" ::= V "ov" + 0 ;;
       ASSERT (V "ov$b" <=? V "ov" + 0 &&? V "ov" + 0 + 8 <=? V "ov$e") ;;
       "mbase"⟦V "$a"⟧ ::= V "out$b" ;;
       "mend"⟦V "$a"⟧ ::= V "out$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      ("$v" ::= V "elen" ;;
       "$a" ::= V "ov" + 8 ;;
       ASSERT (V "ov$b" <=? V "ov" + 8 &&? V "ov" + 8 + 8 <=? V "ov$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      CALL "copy_on" [V "out" + 0, V "out$b", V "out$e", V "p" + 0, V "p$b", V "p$e", V "elen"] ;;
      ("out" ::= G "ret_copy_on" + 0 ;;
       "out$b" ::= G "ret_copy_on$b" ;;
       "out$e" ::= G "ret_copy_on$e") ;;
      ("$v" ::= 0 ;;
       "$a" ::= V "out" + 0 ;;
       ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("out" ::= V "out" + 1 ;;
       "out$b" ::= V "out$b" ;;
       "out$e" ::= V "out$e") ;;
      ("p" ::= V "p" + V "elen" ;;
       "p$b" ::= V "p$b" ;;
       "p$e" ::= V "p$e") ;;
      "ov" ::= V "ov" + 16 ;;
      "ov$b" ::= V "ov$b" ;;
      "ov$e" ::= V "ov$e")) ;;
  G "ret_list_entries" ::= 0 ;;
  RET

def load_be16Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [2] ;;
   ("np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "np" + 0, V "np$b", V "np$e", V "data" + 0, V "data$b", V "data$e", 2] ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 2 <=? V "np$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   G "ret_load_be16" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (V "x") 8) ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def load_be32Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "np" + 0, V "np$b", V "np$e", V "data" + 0, V "data$b", V "data$e", 4] ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 4 <=? V "np$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   G "ret_load_be32" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 255) 24) (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "x") 8) 255) 16)) (BV.bor 32 (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "x") 16) 255) 8) (BV.lshr 32 (V "x") 24)) ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def copy_onBody : Cmd :=
  WHEN (V "len" ==? 0) (
    (G "ret_copy_on" ::= V "dest" + 0 ;;
     G "ret_copy_on$b" ::= V "dest$b" ;;
     G "ret_copy_on$e" ::= V "dest$e") ;;
    RET) ;;
  CALL "memcpy" [V "dest" + 0, V "dest$b", V "dest$e", V "src" + 0, V "src$b", V "src$e", V "len"] ;;
  (G "ret_copy_on" ::= V "dest" + V "len" ;;
   G "ret_copy_on$b" ::= V "dest$b" ;;
   G "ret_copy_on$e" ::= V "dest$e") ;;
  RET

def sys_allocBody : Cmd :=
  CALL "malloc" [V "size"] ;;
  (G "ret_sys_alloc" ::= G "ret_malloc" + 0 ;;
   G "ret_sys_alloc$b" ::= G "ret_malloc$b" ;;
   G "ret_sys_alloc$e" ::= G "ret_malloc$e") ;;
  RET

def pool_allocBody : Cmd :=
  ("$a" ::= V "pool" + 8 ;;
   ASSERT (V "pool$b" <=? V "pool" + 8 &&? V "pool" + 8 + 8 <=? V "pool$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "pool" + 0 ;;
   ASSERT (V "pool$b" <=? V "pool" + 0 &&? V "pool" + 0 + 8 <=? V "pool$e") ;;
   "aux" ::= A "mem" (V "$a") ;;
   "aux$b" ::= A "mbase" (V "$a") ;;
   "aux$e" ::= A "mend" (V "$a")) ;;
  IF (V "f" ==? 1) (
    CALL "sys_alloc" [V "size", V "aux" + 0, V "aux$b", V "aux$e"] ;;
    (G "ret_pool_alloc" ::= G "ret_sys_alloc" + 0 ;;
     G "ret_pool_alloc$b" ::= G "ret_sys_alloc$b" ;;
     G "ret_pool_alloc$e" ::= G "ret_sys_alloc$e") ;;
    RET) (
    STOP)

def pool_defaultBody : Cmd :=
  (G "ret_pool_default" ::= G "g_pool" + 0 ;;
   G "ret_pool_default$b" ::= G "g_pool$b" ;;
   G "ret_pool_default$e" ::= G "g_pool$e") ;;
  RET

/-- A parser of a list of length-prefixed entries (a 16-bit big-endian length,
then that many bytes; zero-length entries are skipped). A first pass checks
the framing and counts; then one allocation holds the entry table (16 bytes
per entry: a pointer at 0, a length at 8) followed by every entry's bytes,
each copied and terminated by a zero byte. The result record (16 bytes: the
count at 0, the table pointer at 8) is reached through the frame record's
pointer at 16. The harness passes the whole input and the default allocator. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_load_be16" : GVar), ("ret_load_be32" : GVar), ("ret_copy_on" : GVar), ("ret_copy_on$b" : GVar), ("ret_copy_on$e" : GVar), ("ret_sys_alloc" : GVar), ("ret_sys_alloc$b" : GVar), ("ret_sys_alloc$e" : GVar), ("ret_pool_alloc" : GVar), ("ret_pool_alloc$b" : GVar), ("ret_pool_alloc$e" : GVar), ("ret_pool_default" : GVar), ("ret_pool_default$b" : GVar), ("ret_pool_default$e" : GVar), ("g_pool" : GVar), ("g_pool$b" : GVar), ("g_pool$e" : GVar), ("ret_list_entries" : GVar), ("h_rv" : GVar), ("h_frame" : GVar), ("h_frame$b" : GVar), ("h_frame$e" : GVar), ("h_lst" : GVar), ("h_lst$b" : GVar), ("h_lst$e" : GVar)]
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
    (("list_entries", proc ["frame", "frame$b", "frame$e", "pl", "pl$b", "pl$e", "pl_n", "pool", "pool$b", "pool$e"] [("lst" : Var), ("lst$b" : Var), ("lst$e" : Var), ("p" : Var), ("p$b" : Var), ("p$e" : Var), ("end" : Var), ("end$b" : Var), ("end$e" : Var), ("out" : Var), ("out$b" : Var), ("out$e" : Var), ("ov" : Var), ("ov$b" : Var), ("ov$e" : Var), ("none" : Var), ("none$b" : Var), ("none$e" : Var), ("elen" : Var), ("cnt" : Var), ("total" : Var), ("$a" : Var), ("$v" : Var)] list_entriesBody) : PName × Proc),
    (("load_be16", proc ["data", "data$b", "data$e"] ["np", "np$b", "np$e", "x", "$a", "$v", "$sp"] load_be16Body) : PName × Proc),
    (("load_be32", proc ["data", "data$b", "data$e"] ["np", "np$b", "np$e", "x", "$a", "$v", "$sp"] load_be32Body) : PName × Proc),
    (("copy_on", proc ["dest", "dest$b", "dest$e", "src", "src$b", "src$e", "len"] ["$a", "$v"] copy_onBody) : PName × Proc),
    (("sys_alloc", proc ["size", "aux", "aux$b", "aux$e"] ["$a", "$v"] sys_allocBody) : PName × Proc),
    (("pool_alloc", proc ["pool", "pool$b", "pool$e", "size"] ["aux", "aux$b", "aux$e", "f", "$a", "$v"] pool_allocBody) : PName × Proc),
    (("pool_default", proc [] ["$a", "$v"] pool_defaultBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T195
