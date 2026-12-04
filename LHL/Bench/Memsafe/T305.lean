/-
  memsafe benchmark `memsafe_305`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T305Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Zlib
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T305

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
  CALL "sum_mod" [G "$in" + 0, G "$in$b", G "$in$e", BV.cast 32 (G "$n")] ;;
  G "h_r" ::= G "ret_sum_mod"

def sum_modBody : Cmd :=
  ("q" ::= V "p" + 0 ;;
   "q$b" ::= V "p$b" ;;
   "q$e" ::= V "p$e") ;;
  "a" ::= 1 ;;
  "b" ::= 0 ;;
  WHILE (V "k" >? 0) (
    IF (V "k" <? 5552) ("m" ::= V "k") ("m" ::= 5552) ;;
    "i" ::= V "m" / 16 ;;
    WHILE (V "i" !=? 0) (
      (("$a" ::= V "q" + 0 ;;
        ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 1 ;;
        ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 2 ;;
        ASSERT (V "q$b" <=? V "q" + 2 &&? V "q" + 2 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 3 ;;
        ASSERT (V "q$b" <=? V "q" + 3 &&? V "q" + 3 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 4 ;;
        ASSERT (V "q$b" <=? V "q" + 4 &&? V "q" + 4 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 5 ;;
        ASSERT (V "q$b" <=? V "q" + 5 &&? V "q" + 5 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 6 ;;
        ASSERT (V "q$b" <=? V "q" + 6 &&? V "q" + 6 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 7 ;;
        ASSERT (V "q$b" <=? V "q" + 7 &&? V "q" + 7 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 8 ;;
        ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 9 ;;
        ASSERT (V "q$b" <=? V "q" + 9 &&? V "q" + 9 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 10 ;;
        ASSERT (V "q$b" <=? V "q" + 10 &&? V "q" + 10 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 11 ;;
        ASSERT (V "q$b" <=? V "q" + 11 &&? V "q" + 11 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 12 ;;
        ASSERT (V "q$b" <=? V "q" + 12 &&? V "q" + 12 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 13 ;;
        ASSERT (V "q$b" <=? V "q" + 13 &&? V "q" + 13 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 14 ;;
        ASSERT (V "q$b" <=? V "q" + 14 &&? V "q" + 14 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       ("$a" ::= V "q" + 15 ;;
        ASSERT (V "q$b" <=? V "q" + 15 &&? V "q" + 15 + 1 <=? V "q$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "a" ::= BV.add 32 (V "a") (V "c") ;;
       "b" ::= BV.add 32 (V "b") (V "a") ;;
       SKIP) ;;
      "i" ::= V "i" - 1 ;;
      "q" ::= V "q" + 16 ;;
      "q$b" ::= V "q$b" ;;
      "q$e" ::= V "q$e") ;;
    "i" ::= V "m" % 16 ;;
    WHILE (V "i" !=? 0) (
      ("$a" ::= V "q" + 0 ;;
       ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("q" ::= V "q" + 1 ;;
       "q$b" ::= V "q$b" ;;
       "q$e" ::= V "q$e") ;;
      "a" ::= BV.add 32 (V "a") (V "c") ;;
      "b" ::= BV.add 32 (V "b") (V "a") ;;
      "i" ::= V "i" - 1) ;;
    "a" ::= BV.urem 32 (V "a") 65521 ;;
    "b" ::= BV.urem 32 (V "b") 65521 ;;
    "k" ::= BV.sub 32 (V "k") (V "m")) ;;
  G "ret_sum_mod" ::= BV.bor 32 (BV.shl 32 (V "b") 16) (V "a") ;;
  RET

/-- The first checksum of the library code over the whole input; the length is
passed as a 32-bit unsigned value. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_sum_mod" : GVar), ("h_r" : GVar)]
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
    ("main", proc [] ["$a", "$v"] mainBody),
    ("sum_mod", proc ["p", "p$b", "p$e", "k"] ["q", "q$b", "q$e", "a", "b", "m", "i", "c", "$a", "$v"] sum_modBody)]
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

end LHL.Bench.Memsafe.T305
