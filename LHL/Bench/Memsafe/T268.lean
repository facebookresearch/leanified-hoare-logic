/-
  memsafe benchmark `memsafe_268`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T268Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T268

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
  CALL "init_res_sym" [] ;;
  (CALL "malloc" [11568] ;;
   (G "h_dec" ::= G "ret_malloc" + 0 ;;
    G "h_dec$b" ::= G "ret_malloc$b" ;;
    G "h_dec$e" ::= G "ret_malloc$e") ;;
   CALL "memset" [G "h_dec" + 0, G "h_dec$b", G "h_dec$e", 0, 11568]) ;;
  IF (G "$n" <? 2) (
    G "h_short" ::= 1) (
    G "h_short" ::= 0 ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_nsym" ::= 257 + BV.band 32 (V "c") 31 ;;
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_ndist" ::= 1 + BV.band 32 (V "c") 31 ;;
    "i" ::= 0 ;;
    WHILE (V "i" <? G "h_nsym" + G "h_ndist" &&? 2 + V "i" <? G "$n") (
      ("$a" ::= G "$in" + (2 + V "i") ;;
       ASSERT (G "$in$b" <=? G "$in" + (2 + V "i") &&? G "$in" + (2 + V "i") + 1 <=? G "$in$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= G "h_dec" + 0 ;;
       "$v" ::= 457 ;;
       ASSERT (V "$v" >=? 0 &&? G "h_dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? G "h_dec$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$v" ::= BV.band 32 (V "c") 15 ;;
       "$a" ::= V "q" + V "i" ;;
       ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "i" ::= V "i" + 1)) ;;
  WHEN (G "h_short" ==? 0) (
    CALL "fill_sym_table" [G "h_dec" + 0, G "h_dec$b", G "h_dec$e", G "h_nsym", G "h_ndist"])

def fill_code_tableBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [64] ;;
   ("counts" ::= G "ret_alloca" + 0 ;;
    "counts$b" ::= G "ret_alloca$b" ;;
    "counts$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [64] ;;
   ("starts" ::= G "ret_alloca" + 0 ;;
    "starts$b" ::= G "ret_alloca$b" ;;
    "starts$e" ::= G "ret_alloca$e") ;;
   "len" ::= 0 ;;
   WHILE (V "len" <=? V "top_len") (
     ("$v" ::= 0 ;;
      "$a" ::= V "counts" + 4 * V "len" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     "len" ::= BV.add 32 (V "len") 1) ;;
   "sym" ::= 0 ;;
   WHILE (V "sym" <? V "nsyms") (
     ("$a" ::= V "lns" + V "sym" ;;
      ASSERT (V "lns$b" <=? V "lns" + V "sym" &&? V "lns" + V "sym" + 1 <=? V "lns$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "counts" + 4 * V "x" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "x" &&? V "counts" + 4 * V "x" + 4 <=? V "counts$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= BV.add 32 (V "y") 1 ;;
      "$a" ::= V "counts" + 4 * V "x" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "x" &&? V "counts" + 4 * V "x" + 4 <=? V "counts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     "sym" ::= BV.add 32 (V "sym") 1) ;;
   ("go" ::= 0 ;;
    WHEN (V "top_len" >? 1) (
      ("$a" ::= V "counts" + 4 * V "top_len" ;;
       ASSERT (V "counts$b" <=? V "counts" + 4 * V "top_len" &&? V "counts" + 4 * V "top_len" + 4 <=? V "counts$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "y" ==? 0) ("go" ::= 1))) ;;
   WHILE (V "go" ==? 1) (
     "top_len" ::= BV.sub 32 (V "top_len") 1 ;;
     "go" ::= 0 ;;
     WHEN (V "top_len" >? 1) (
       ("$a" ::= V "counts" + 4 * V "top_len" ;;
        ASSERT (V "counts$b" <=? V "counts" + 4 * V "top_len" &&? V "counts" + 4 * V "top_len" + 4 <=? V "counts$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "y" ==? 0) ("go" ::= 1))) ;;
   WHEN (V "tbits_out" !=? 0) (
     WHEN (V "top_len" <? V "tbits") ("tbits" ::= V "top_len") ;;
     "$v" ::= V "tbits" ;;
     "$a" ::= V "tbits_out" + 0 ;;
     ASSERT (V "tbits_out$b" <=? V "tbits_out" + 0 &&? V "tbits_out" + 0 + 4 <=? V "tbits_out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "starts" + 0 ;;
    ASSERT (V "starts$b" <=? V "starts" + 0 &&? V "starts" + 0 + 4 <=? V "starts$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$a" ::= V "counts" + 0 ;;
    ASSERT (V "counts$b" <=? V "counts" + 0 &&? V "counts" + 0 + 4 <=? V "counts$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$v" ::= V "y" ;;
    "$a" ::= V "starts" + 4 ;;
    ASSERT (V "starts$b" <=? V "starts" + 4 &&? V "starts" + 4 + 4 <=? V "starts$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   "used" ::= 0 ;;
   "len" ::= 1 ;;
   WHILE (V "len" <? V "top_len") (
     ("$a" ::= V "starts" + 4 * V "len" ;;
      ASSERT (V "starts$b" <=? V "starts" + 4 * V "len" &&? V "starts" + 4 * V "len" + 4 <=? V "starts$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$a" ::= V "counts" + 4 * V "len" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
      "z" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= BV.add 32 (V "y") (V "z") ;;
      "$a" ::= V "starts" + 4 * (V "len" + 1) ;;
      ASSERT (V "starts$b" <=? V "starts" + 4 * (V "len" + 1) &&? V "starts" + 4 * (V "len" + 1) + 4 <=? V "starts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$a" ::= V "counts" + 4 * V "len" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
      "z" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "used" ::= BV.add 32 (BV.shl 32 (V "used") 1) (V "z") ;;
     "len" ::= BV.add 32 (V "len") 1) ;;
   ("$a" ::= V "counts" + 4 * V "len" ;;
    ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
    "z" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "used" ::= BV.add 32 (BV.shl 32 (V "used") 1) (V "z") ;;
   "sym" ::= 0 ;;
   WHILE (V "sym" <? V "nsyms") (
     ("$a" ::= V "lns" + V "sym" ;;
      ASSERT (V "lns$b" <=? V "lns" + V "sym" &&? V "lns" + V "sym" + 1 <=? V "lns$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "starts" + 4 * V "x" ;;
      ASSERT (V "starts$b" <=? V "starts" + 4 * V "x" &&? V "starts" + 4 * V "x" + 4 <=? V "starts$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= BV.add 32 (V "y") 1 ;;
      "$a" ::= V "starts" + 4 * V "x" ;;
      ASSERT (V "starts$b" <=? V "starts" + 4 * V "x" &&? V "starts" + 4 * V "x" + 4 <=? V "starts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= V "sym" ;;
      "$a" ::= V "srt" + 2 * V "y" ;;
      ASSERT (V "srt$b" <=? V "srt" + 2 * V "y" &&? V "srt" + 2 * V "y" + 2 <=? V "srt$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "sym" ::= BV.add 32 (V "sym") 1) ;;
   ("$a" ::= V "starts" + 0 ;;
    ASSERT (V "starts$b" <=? V "starts" + 0 &&? V "starts" + 0 + 4 <=? V "starts$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("srt" ::= V "srt" + 2 * V "y" ;;
    "srt$b" ::= V "srt$b" ;;
    "srt$e" ::= V "srt$e") ;;
   WHEN (BV.shl 32 1 (V "top_len") <? V "used") (
     G "ret_fill_code_table" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "used" <? BV.shl 32 1 (V "top_len")) (
     IF (V "used" ==? 0) (
       "sym" ::= 0) (
       "bad" ::= 0 ;;
       IF (V "used" !=? BV.shl 32 1 (BV.sub 32 (V "top_len") 1)) (
         "bad" ::= 1) (
         ("$a" ::= V "counts" + 4 ;;
          ASSERT (V "counts$b" <=? V "counts" + 4 &&? V "counts" + 4 + 4 <=? V "counts$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "y" !=? 1) ("bad" ::= 1)) ;;
       WHEN (V "bad" ==? 1) (
         G "ret_fill_code_table" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       "$a" ::= V "srt" + 0 ;;
       ASSERT (V "srt$b" <=? V "srt" + 0 &&? V "srt" + 0 + 2 <=? V "srt$e") ;;
       "sym" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     (("$a" ::= V "res" + 4 * V "sym" ;;
       ASSERT (V "res$b" <=? V "res" + 4 * V "sym" &&? V "res" + 4 * V "sym" + 4 <=? V "res$e") ;;
       "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "entry" ::= BV.add 32 (BV.add 32 (V "entry") (BV.shl 32 1 8)) 1) ;;
     "i" ::= 0 ;;
     WHILE (V "i" <? BV.shl 32 1 (V "tbits")) (
       ("$v" ::= V "entry" ;;
        "$a" ::= V "tbl" + 4 * V "i" ;;
        ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "i" &&? V "tbl" + 4 * V "i" + 4 <=? V "tbl$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       "i" ::= BV.add 32 (V "i") 1) ;;
     G "ret_fill_code_table" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "cw" ::= 0 ;;
   "len" ::= 1 ;;
   ("$a" ::= V "counts" + 4 * V "len" ;;
    ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
    "count" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHILE (V "count" ==? 0) (
     "len" ::= BV.add 32 (V "len") 1 ;;
     "$a" ::= V "counts" + 4 * V "len" ;;
     ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
     "count" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "end" ::= BV.shl 32 1 (V "len") ;;
   WHILE (V "len" <=? V "tbits") (
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       ("$a" ::= V "srt" + 0 ;;
        ASSERT (V "srt$b" <=? V "srt" + 0 &&? V "srt" + 0 + 2 <=? V "srt$e") ;;
        "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       ("srt" ::= V "srt" + 2 ;;
        "srt$b" ::= V "srt$b" ;;
        "srt$e" ::= V "srt$e") ;;
       (("$a" ::= V "res" + 4 * V "s" ;;
         ASSERT (V "res$b" <=? V "res" + 4 * V "s" &&? V "res" + 4 * V "s" + 4 <=? V "res$e") ;;
         "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "entry" ::= BV.add 32 (BV.add 32 (V "entry") (BV.shl 32 (V "len") 8)) (V "len")) ;;
       ("$v" ::= V "entry" ;;
        "$a" ::= V "tbl" + 4 * V "cw" ;;
        ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "cw" &&? V "tbl" + 4 * V "cw" + 4 <=? V "tbl$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       WHEN (V "cw" ==? BV.sub 32 (V "end") 1) (
         WHILE (V "len" <? V "tbits") (
           (CALL "memcpy" [V "tbl" + 4 * V "end", V "tbl$b", V "tbl$e", V "tbl" + 0, V "tbl$b", V "tbl$e", BV.mul 64 (V "end") 4] ;;
            "end" ::= BV.shl 32 (V "end") 1) ;;
           "len" ::= BV.add 32 (V "len") 1) ;;
         G "ret_fill_code_table" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       (CALL "top_bit" [BV.xor 32 (V "cw") (BV.sub 32 (V "end") 1)] ;;
        "bit" ::= BV.shl 32 1 (G "ret_top_bit") ;;
        "cw" ::= BV.band 32 (V "cw") (BV.sub 32 (V "bit") 1) ;;
        "cw" ::= BV.bor 32 (V "cw") (V "bit")) ;;
       "count" ::= BV.sub 32 (V "count") 1 ;;
       WHEN (V "count" ==? 0) ("go" ::= 0)) ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       "len" ::= BV.add 32 (V "len") 1 ;;
       WHEN (V "len" <=? V "tbits") (
         CALL "memcpy" [V "tbl" + 4 * V "end", V "tbl$b", V "tbl$e", V "tbl" + 0, V "tbl$b", V "tbl$e", BV.mul 64 (V "end") 4] ;;
         "end" ::= BV.shl 32 (V "end") 1) ;;
       ("$a" ::= V "counts" + 4 * V "len" ;;
        ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
        "count" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "count" !=? 0) ("go" ::= 0))) ;;
   "end" ::= BV.shl 32 1 (V "tbits") ;;
   "pfx" ::= 4294967295 ;;
   "sub_at" ::= 0 ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     WHEN (BV.band 32 (V "cw") (BV.sub 32 (BV.shl 32 1 (V "tbits")) 1) !=? V "pfx") (
       "pfx" ::= BV.band 32 (V "cw") (BV.sub 32 (BV.shl 32 1 (V "tbits")) 1) ;;
       "sub_at" ::= V "end" ;;
       "sub_bits" ::= BV.sub 32 (V "len") (V "tbits") ;;
       "used" ::= V "count" ;;
       WHILE (V "used" <? BV.shl 32 1 (V "sub_bits")) (
         "sub_bits" ::= BV.add 32 (V "sub_bits") 1 ;;
         ("$a" ::= V "counts" + 4 * BV.add 32 (V "tbits") (V "sub_bits") ;;
          ASSERT (V "counts$b" <=? V "counts" + 4 * BV.add 32 (V "tbits") (V "sub_bits") &&? V "counts" + 4 * BV.add 32 (V "tbits") (V "sub_bits") + 4 <=? V "counts$e") ;;
          "z" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         "used" ::= BV.add 32 (BV.shl 32 (V "used") 1) (V "z")) ;;
       "end" ::= BV.add 32 (V "sub_at") (BV.shl 32 1 (V "sub_bits")) ;;
       "$v" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (V "sub_at") 16) 49152) (BV.shl 32 (V "sub_bits") 8)) (V "tbits") ;;
       "$a" ::= V "tbl" + 4 * V "pfx" ;;
       ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "pfx" &&? V "tbl" + 4 * V "pfx" + 4 <=? V "tbl$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
     ("$a" ::= V "srt" + 0 ;;
      ASSERT (V "srt$b" <=? V "srt" + 0 &&? V "srt" + 0 + 2 <=? V "srt$e") ;;
      "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("srt" ::= V "srt" + 2 ;;
      "srt$b" ::= V "srt$b" ;;
      "srt$e" ::= V "srt$e") ;;
     (("$a" ::= V "res" + 4 * V "s" ;;
       ASSERT (V "res$b" <=? V "res" + 4 * V "s" &&? V "res" + 4 * V "s" + 4 <=? V "res$e") ;;
       "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "entry" ::= BV.add 32 (BV.add 32 (V "entry") (BV.shl 32 (BV.sub 32 (V "len") (V "tbits")) 8)) (BV.sub 32 (V "len") (V "tbits"))) ;;
     "i" ::= BV.add 32 (V "sub_at") (BV.lshr 32 (V "cw") (V "tbits")) ;;
     "step" ::= BV.shl 32 1 (BV.sub 32 (V "len") (V "tbits")) ;;
     ("$v" ::= V "entry" ;;
      "$a" ::= V "tbl" + 4 * V "i" ;;
      ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "i" &&? V "tbl" + 4 * V "i" + 4 <=? V "tbl$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     "i" ::= BV.add 32 (V "i") (V "step") ;;
     WHILE (V "i" <? V "end") (
       ("$v" ::= V "entry" ;;
        "$a" ::= V "tbl" + 4 * V "i" ;;
        ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "i" &&? V "tbl" + 4 * V "i" + 4 <=? V "tbl$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       "i" ::= BV.add 32 (V "i") (V "step")) ;;
     WHEN (V "cw" ==? BV.sub 32 (BV.shl 32 1 (V "len")) 1) (
       G "ret_fill_code_table" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     (CALL "top_bit" [BV.xor 32 (V "cw") (BV.sub 32 (BV.shl 32 1 (V "len")) 1)] ;;
      "bit" ::= BV.shl 32 1 (G "ret_top_bit") ;;
      "cw" ::= BV.band 32 (V "cw") (BV.sub 32 (V "bit") 1) ;;
      "cw" ::= BV.bor 32 (V "cw") (V "bit")) ;;
     "count" ::= BV.sub 32 (V "count") 1 ;;
     WHILE (V "count" ==? 0) (
       "len" ::= BV.add 32 (V "len") 1 ;;
       "$a" ::= V "counts" + 4 * V "len" ;;
       ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
       "count" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))))) ;;
  G "stk_top" ::= V "$sp"

def top_bitBody : Cmd :=
  "i" ::= 0 ;;
  "v" ::= BV.lshr 32 (V "v") 1 ;;
  WHILE (V "v" !=? 0) (
    "i" ::= BV.add 32 (V "i") 1 ;;
    "v" ::= BV.lshr 32 (V "v") 1) ;;
  G "ret_top_bit" ::= V "i" ;;
  RET

def fill_sym_tableBody : Cmd :=
  ("$a" ::= V "dec" + 0 ;;
   "$v" ::= 9368 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "t" ::= V "$a" ;;
   "t$b" ::= V "$a" ;;
   "t$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "dec" + 0 ;;
   "$v" ::= 457 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "l" ::= V "$a" ;;
   "l$b" ::= V "$a" ;;
   "l$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "dec" + 10976 ;;
   "$v" ::= 576 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "o" ::= V "$a" ;;
   "o$b" ::= V "$a" ;;
   "o$e" ::= V "$a" + V "$v") ;;
  ("w" ::= V "dec" + 11556 ;;
   "w$b" ::= V "dec$b" ;;
   "w$e" ::= V "dec$e") ;;
  CALL "fill_code_table" [(V "t" + 0 : Expr), (V "t$b" : Expr), (V "t$e" : Expr), (V "l" + 0 : Expr), (V "l$b" : Expr), (V "l$e" : Expr), (V "nsym" : Expr), (G "g_res_sym" + 0 : Expr), (G "g_res_sym$b" : Expr), (G "g_res_sym$e" : Expr), (11 : Expr), (15 : Expr), (V "o" + 0 : Expr), (V "o$b" : Expr), (V "o$e" : Expr), (V "w" + 0 : Expr), (V "w$b" : Expr), (V "w$e" : Expr)] ;;
  G "ret_fill_sym_table" ::= G "ret_fill_code_table" ;;
  RET

def init_res_symBody : Cmd :=
  CALL "galloc" [1152] ;;
  (G "g_res_sym" ::= G "ret_galloc" + 0 ;;
   G "g_res_sym$b" ::= G "ret_galloc$b" ;;
   G "g_res_sym$e" ::= G "ret_galloc$e") ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 256) (
    ("$v" ::= 2147483648 + V "i" * 65536 ;;
     "$a" ::= G "g_res_sym" + 4 * V "i" ;;
     ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 4 * V "i" &&? G "g_res_sym" + 4 * V "i" + 4 <=? G "g_res_sym$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "i" ::= V "i" + 1) ;;
  ("$v" ::= 40960 ;;
   "$a" ::= G "g_res_sym" + 4 * 256 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 4 * 256 &&? G "g_res_sym" + 4 * 256 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 196608 ;;
   "$a" ::= G "g_res_sym" + 1028 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1028 &&? G "g_res_sym" + 1028 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 262144 ;;
   "$a" ::= G "g_res_sym" + 1032 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1032 &&? G "g_res_sym" + 1032 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 327680 ;;
   "$a" ::= G "g_res_sym" + 1036 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1036 &&? G "g_res_sym" + 1036 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 393216 ;;
   "$a" ::= G "g_res_sym" + 1040 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1040 &&? G "g_res_sym" + 1040 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 458752 ;;
   "$a" ::= G "g_res_sym" + 1044 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1044 &&? G "g_res_sym" + 1044 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 524288 ;;
   "$a" ::= G "g_res_sym" + 1048 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1048 &&? G "g_res_sym" + 1048 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 589824 ;;
   "$a" ::= G "g_res_sym" + 1052 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1052 &&? G "g_res_sym" + 1052 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 655360 ;;
   "$a" ::= G "g_res_sym" + 1056 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1056 &&? G "g_res_sym" + 1056 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 720897 ;;
   "$a" ::= G "g_res_sym" + 1060 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1060 &&? G "g_res_sym" + 1060 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 851969 ;;
   "$a" ::= G "g_res_sym" + 1064 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1064 &&? G "g_res_sym" + 1064 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 983041 ;;
   "$a" ::= G "g_res_sym" + 1068 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1068 &&? G "g_res_sym" + 1068 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1114113 ;;
   "$a" ::= G "g_res_sym" + 1072 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1072 &&? G "g_res_sym" + 1072 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1245186 ;;
   "$a" ::= G "g_res_sym" + 1076 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1076 &&? G "g_res_sym" + 1076 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1507330 ;;
   "$a" ::= G "g_res_sym" + 1080 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1080 &&? G "g_res_sym" + 1080 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1769474 ;;
   "$a" ::= G "g_res_sym" + 1084 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1084 &&? G "g_res_sym" + 1084 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2031618 ;;
   "$a" ::= G "g_res_sym" + 1088 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1088 &&? G "g_res_sym" + 1088 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2293763 ;;
   "$a" ::= G "g_res_sym" + 1092 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1092 &&? G "g_res_sym" + 1092 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2818051 ;;
   "$a" ::= G "g_res_sym" + 1096 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1096 &&? G "g_res_sym" + 1096 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 3342339 ;;
   "$a" ::= G "g_res_sym" + 1100 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1100 &&? G "g_res_sym" + 1100 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 3866627 ;;
   "$a" ::= G "g_res_sym" + 1104 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1104 &&? G "g_res_sym" + 1104 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 4390916 ;;
   "$a" ::= G "g_res_sym" + 1108 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1108 &&? G "g_res_sym" + 1108 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 5439492 ;;
   "$a" ::= G "g_res_sym" + 1112 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1112 &&? G "g_res_sym" + 1112 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 6488068 ;;
   "$a" ::= G "g_res_sym" + 1116 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1116 &&? G "g_res_sym" + 1116 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 7536644 ;;
   "$a" ::= G "g_res_sym" + 1120 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1120 &&? G "g_res_sym" + 1120 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 8585221 ;;
   "$a" ::= G "g_res_sym" + 1124 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1124 &&? G "g_res_sym" + 1124 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 10682373 ;;
   "$a" ::= G "g_res_sym" + 1128 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1128 &&? G "g_res_sym" + 1128 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 12779525 ;;
   "$a" ::= G "g_res_sym" + 1132 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1132 &&? G "g_res_sym" + 1132 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 14876677 ;;
   "$a" ::= G "g_res_sym" + 1136 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1136 &&? G "g_res_sym" + 1136 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 16908288 ;;
   "$a" ::= G "g_res_sym" + 1140 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1140 &&? G "g_res_sym" + 1140 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 16908288 ;;
   "$a" ::= G "g_res_sym" + 1144 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1144 &&? G "g_res_sym" + 1144 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 16908288 ;;
   "$a" ::= G "g_res_sym" + 1148 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1148 &&? G "g_res_sym" + 1148 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  SKIP

/-- Lookup table of the symbol code, built from 257 to 288 code lengths of at
most 15 bits taken from the input: `symHarness` over
`fillSymTable`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_fill_code_table" : GVar), ("ret_top_bit" : GVar), ("g_res_hdr" : GVar), ("g_res_hdr$b" : GVar), ("g_res_hdr$e" : GVar), ("g_res_sym" : GVar), ("g_res_sym$b" : GVar), ("g_res_sym$e" : GVar), ("g_res_dist" : GVar), ("g_res_dist$b" : GVar), ("g_res_dist$e" : GVar), ("h_short" : GVar), ("h_nsym" : GVar), ("h_ndist" : GVar), ("h_dec" : GVar), ("h_dec$b" : GVar), ("h_dec$e" : GVar), ("ret_fill_sym_table" : GVar)]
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
    (("main", proc [] ["i", "c", "q", "q$b", "q$e", "$a", "$v"] mainBody) : PName × Proc),
    (("fill_code_table", proc [("tbl" : Var), ("tbl$b" : Var), ("tbl$e" : Var), ("lns" : Var), ("lns$b" : Var), ("lns$e" : Var), ("nsyms" : Var), ("res" : Var), ("res$b" : Var), ("res$e" : Var), ("tbits" : Var), ("top_len" : Var), ("srt" : Var), ("srt$b" : Var), ("srt$e" : Var), ("tbits_out" : Var), ("tbits_out$b" : Var), ("tbits_out$e" : Var)] [("counts" : Var), ("counts$b" : Var), ("counts$e" : Var), ("starts" : Var), ("starts$b" : Var), ("starts$e" : Var), ("sym" : Var), ("cw" : Var), ("len" : Var), ("count" : Var), ("used" : Var), ("end" : Var), ("pfx" : Var), ("sub_at" : Var), ("sub_bits" : Var), ("entry" : Var), ("i" : Var), ("step" : Var), ("bit" : Var), ("x" : Var), ("y" : Var), ("z" : Var), ("go" : Var), ("bad" : Var), ("s" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] fill_code_tableBody) : PName × Proc),
    (("top_bit", proc ["v"] ["i", "$a", "$v"] top_bitBody) : PName × Proc),
    (("fill_sym_table", proc ["dec", "dec$b", "dec$e", "nsym", "ndist"] ["t", "t$b", "t$e", "l", "l$b", "l$e", "o", "o$b", "o$e", "w", "w$b", "w$e", "$a", "$v"] fill_sym_tableBody) : PName × Proc),
    (("init_res_sym", proc [] ["i", "$a", "$v"] init_res_symBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T268
