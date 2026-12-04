/-
  memsafe benchmark `memsafe_556`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T556Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Zlib
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T556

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
  CALL "malloc" [1280] ;;
  (G "h_st" ::= G "ret_malloc" + 0 ;;
   G "h_st$b" ::= G "ret_malloc$b" ;;
   G "h_st$e" ::= G "ret_malloc$e") ;;
  CALL "memset" [G "h_st" + 0, G "h_st$b", G "h_st$e", 0, 1280] ;;
  ("$v" ::= G "$in" ;;
   "$a" ::= G "h_st" + 0 ;;
   ASSERT (G "h_st$b" <=? G "h_st" + 0 &&? G "h_st" + 0 + 8 <=? G "h_st$e") ;;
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
  ("e" ::= G "$in" + G "$n" ;;
   "e$b" ::= G "$in$b" ;;
   "e$e" ::= G "$in$e") ;;
  ("$v" ::= V "e" ;;
   "$a" ::= G "h_st" + 8 ;;
   ASSERT (G "h_st$b" <=? G "h_st" + 8 &&? G "h_st" + 8 + 8 <=? G "h_st$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "e$b" ;;
   "mend"⟦V "$a"⟧ ::= V "e$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  CALL "malloc" [32] ;;
  (G "h_out" ::= G "ret_malloc" + 0 ;;
   G "h_out$b" ::= G "ret_malloc$b" ;;
   G "h_out$e" ::= G "ret_malloc$e") ;;
  ("$v" ::= G "h_out" ;;
   "$a" ::= G "h_st" + 32 ;;
   ASSERT (G "h_st$b" <=? G "h_st" + 32 &&? G "h_st" + 32 + 8 <=? G "h_st$e") ;;
   "mbase"⟦V "$a"⟧ ::= G "h_out$b" ;;
   "mend"⟦V "$a"⟧ ::= G "h_out$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= G "h_out" ;;
   "$a" ::= G "h_st" + 40 ;;
   ASSERT (G "h_st$b" <=? G "h_st" + 40 &&? G "h_st" + 40 + 8 <=? G "h_st$e") ;;
   "mbase"⟦V "$a"⟧ ::= G "h_out$b" ;;
   "mend"⟦V "$a"⟧ ::= G "h_out$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("e" ::= G "h_out" + 32 ;;
   "e$b" ::= G "h_out$b" ;;
   "e$e" ::= G "h_out$e") ;;
  ("$v" ::= V "e" ;;
   "$a" ::= G "h_st" + 48 ;;
   ASSERT (G "h_st$b" <=? G "h_st" + 48 &&? G "h_st" + 48 + 8 <=? G "h_st$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "e$b" ;;
   "mend"⟦V "$a"⟧ ::= V "e$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    CALL "copy_block" [G "h_st" + 0, G "h_st$b", G "h_st$e"] ;;
    G "h_r" ::= G "ret_copy_block" ;;
    IF (G "h_r" ==? 0) (
      ("$a" ::= G "h_st" + 0 ;;
       ASSERT (G "h_st$b" <=? G "h_st" + 0 &&? G "h_st" + 0 + 8 <=? G "h_st$e") ;;
       "s" ::= A "mem" (V "$a") ;;
       "s$b" ::= A "mbase" (V "$a") ;;
       "s$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= G "h_st" + 8 ;;
       ASSERT (G "h_st$b" <=? G "h_st" + 8 &&? G "h_st" + 8 + 8 <=? G "h_st$e") ;;
       "se" ::= A "mem" (V "$a") ;;
       "se$b" ::= A "mbase" (V "$a") ;;
       "se$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "s" ==? V "se") ("go" ::= 0)) (
      "go" ::= 0))

def get_u16Body : Cmd :=
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "lo" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "p" + 1 ;;
   ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
   "hi" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_get_u16" ::= BV.bor 32 (V "lo") (BV.shl 32 (V "hi") 8) ;;
  RET

def copy_blockBody : Cmd :=
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "se" ::= A "mem" (V "$a") ;;
   "se$b" ::= A "mbase" (V "$a") ;;
   "se$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "se" - V "s" <? 4) (
    G "ret_copy_block" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  CALL "get_u16" [V "s" + 0, V "s$b", V "s$e"] ;;
  "n" ::= G "ret_get_u16" ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  CALL "get_u16" [V "s" + 2, V "s$b", V "s$e"] ;;
  "inv" ::= G "ret_get_u16" ;;
  WHEN (V "n" !=? BV.band 32 (BV.compl 32 (V "inv")) 65535) (
    G "ret_copy_block" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  ("s" ::= V "s" + 4 ;;
   "s$b" ::= V "s$b" ;;
   "s$e" ::= V "s$e") ;;
  ("$v" ::= V "s" ;;
   "$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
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
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "se" ::= A "mem" (V "$a") ;;
   "se$b" ::= A "mbase" (V "$a") ;;
   "se$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
   "s" ::= A "mem" (V "$a") ;;
   "s$b" ::= A "mbase" (V "$a") ;;
   "s$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "se" - V "s" <? V "n") (
    G "ret_copy_block" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "st" + 48 ;;
   ASSERT (V "st$b" <=? V "st" + 48 &&? V "st" + 48 + 8 <=? V "st$e") ;;
   "pe" ::= A "mem" (V "$a") ;;
   "pe$b" ::= A "mbase" (V "$a") ;;
   "pe$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "st" + 40 ;;
   ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "pe" - V "p" <? V "n") (
    G "ret_copy_block" ::= -5 ;;
    RET) ;;
  WHILE (V "n" !=? 0) (
    "n" ::= BV.sub 32 (V "n") 1 ;;
    ("$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
     "s" ::= A "mem" (V "$a") ;;
     "s$b" ::= A "mbase" (V "$a") ;;
     "s$e" ::= A "mend" (V "$a")) ;;
    ("s1" ::= V "s" + 1 ;;
     "s1$b" ::= V "s$b" ;;
     "s1$e" ::= V "s$e") ;;
    ("$v" ::= V "s1" ;;
     "$a" ::= V "st" + 0 ;;
     ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "s1$b" ;;
     "mend"⟦V "$a"⟧ ::= V "s1$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "st" + 40 ;;
     ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    ("p1" ::= V "p" + 1 ;;
     "p1$b" ::= V "p$b" ;;
     "p1$e" ::= V "p$e") ;;
    ("$v" ::= V "p1" ;;
     "$a" ::= V "st" + 40 ;;
     ASSERT (V "st$b" <=? V "st" + 40 &&? V "st" + 40 + 8 <=? V "st$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "p1$b" ;;
     "mend"⟦V "$a"⟧ ::= V "p1$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= V "c" ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  "n" ::= BV.sub 32 (V "n") 1 ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "st" + 20 ;;
   ASSERT (V "st$b" <=? V "st" + 20 &&? V "st" + 20 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_copy_block" ::= 0 ;;
  RET

/-- `copy_block` of the library code over a zeroed reader state on the input,
with an output buffer of 32 bytes, called again while it succeeds and input
remains. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_get_u16" : GVar), ("ret_copy_block" : GVar), ("h_r" : GVar), ("h_st" : GVar), ("h_st$b" : GVar), ("h_st$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
  arrays := [("mem", G "mem_cap" + G "stk_cap"), ("mbase", G "mem_cap" + G "stk_cap"), ("mend", G "mem_cap" + G "stk_cap")]
  procs := [
    ("malloc", proc ["sz"] ["$a", "$v"] mallocBody),
    ("alloca", proc ["sz"] ["$a", "$v"] allocaBody),
    ("galloc", proc ["sz"] ["i", "$a", "$v"] gallocBody),
    ("calloc", proc ["n", "m"] ["sz", "i", "$a", "$v"] callocBody),
    ("free", proc ["p", "p$b", "p$e"] ["$a", "$v"] freeBody),
    ("realloc", proc ["p", "p$b", "p$e", "sz"] ["i", "k", "$a", "$v"] reallocBody),
    ("memcpy", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memcpyBody),
    ("memmove", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memmoveBody),
    ("memset", proc ["d", "d$b", "d$e", "c", "n"] ["i", "$a", "$v"] memsetBody),
    ("memcmp", proc ["a", "a$b", "a$e", "b", "b$b", "b$e", "n"] ["i", "r", "$a", "$v"] memcmpBody),
    ("strlen", proc ["s", "s$b", "s$e"] ["i", "c", "$a", "$v"] strlenBody),
    ("memchr", proc ["s", "s$b", "s$e", "c", "n"] ["i", "x", "go", "$a", "$v"] memchrBody),
    ("main", proc [] ["e", "e$b", "e$e", "s", "s$b", "s$e", "se", "se$b", "se$e", "go", "$a", "$v"] mainBody),
    ("get_u16", proc ["p", "p$b", "p$e"] ["lo", "hi", "$a", "$v"] get_u16Body),
    ("copy_block", proc ["st", "st$b", "st$e"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("s1" : Var), ("s1$b" : Var), ("s1$e" : Var), ("se" : Var), ("se$b" : Var), ("se$e" : Var), ("p" : Var), ("p$b" : Var), ("p$e" : Var), ("p1" : Var), ("p1$b" : Var), ("p1$e" : Var), ("pe" : Var), ("pe$b" : Var), ("pe$e" : Var), ("n" : Var), ("inv" : Var), ("c" : Var), ("$a" : Var), ("$v" : Var)] copy_blockBody)]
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

end LHL.Bench.Memsafe.T556
