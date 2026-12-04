/-
  memsafe benchmark `memsafe_605`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T605Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T605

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
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_l" ::= V "x" ;;
    WHEN (G "$n" - 1 <? G "h_l") (G "h_l" ::= G "$n" - 1) ;;
    CALL "make_text" [G "$in" + 1, G "$in$b", G "$in$e", G "h_l"] ;;
    (G "h_a" ::= G "ret_make_text" + 0 ;;
     G "h_a$b" ::= G "ret_make_text$b" ;;
     G "h_a$e" ::= G "ret_make_text$e") ;;
    CALL "make_text" [G "$in" + (1 + G "h_l"), G "$in$b", G "$in$e", G "$n" - 1 - G "h_l"] ;;
    (G "h_b" ::= G "ret_make_text" + 0 ;;
     G "h_b$b" ::= G "ret_make_text$b" ;;
     G "h_b$e" ::= G "ret_make_text$e") ;;
    IF (G "h_a" ==? 0 ||? G "h_b" ==? 0) (
      G "h_nomem" ::= 1) (
      CALL "order_names" [G "h_a" + 0, G "h_a$b", G "h_a$e", G "h_b" + 0, G "h_b$b", G "h_b$e"] ;;
      G "h_r" ::= G "ret_order_names"))

def order_namesBody : Cmd :=
  "z" ::= 1 ;;
  "i" ::= 0 ;;
  "dp" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "l" + V "i" ;;
     ASSERT (V "l$b" <=? V "l" + V "i" &&? V "l" + V "i" + 1 <=? V "l$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "r" + V "i" ;;
     ASSERT (V "r$b" <=? V "r" + V "i" &&? V "r" + V "i" + 1 <=? V "r$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? V "y") (
      ("$a" ::= V "l" + V "i" ;;
       ASSERT (V "l$b" <=? V "l" + V "i" &&? V "l" + V "i" + 1 <=? V "l$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" ==? 0) (
        G "ret_order_names" ::= 0 ;;
        RET) ;;
      CALL "is_dec" [V "c"] ;;
      IF (G "ret_is_dec" ==? 0) (
        "dp" ::= BV.add 64 (V "i") 1 ;;
        "z" ::= 1) (
        WHEN (V "c" !=? 48) ("z" ::= 0)) ;;
      "i" ::= BV.add 64 (V "i") 1) (
      "go" ::= 0)) ;;
  ("$a" ::= V "l" + V "dp" ;;
   ASSERT (V "l$b" <=? V "l" + V "dp" &&? V "l" + V "dp" + 1 <=? V "l$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (BV.ult 32 (V "x" - 49) 9) (
    ("$a" ::= V "r" + V "dp" ;;
     ASSERT (V "r$b" <=? V "r" + V "dp" &&? V "r" + V "dp" + 1 <=? V "r$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (BV.ult 32 (V "y" - 49) 9) ("t" ::= 1) ("t" ::= 0)) (
    "t" ::= 0) ;;
  IF (V "t" ==? 1) (
    "j" ::= V "i" ;;
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1) (
      ("$a" ::= V "l" + V "j" ;;
       ASSERT (V "l$b" <=? V "l" + V "j" &&? V "l" + V "j" + 1 <=? V "l$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      CALL "is_dec" [V "x"] ;;
      IF (G "ret_is_dec" ==? 0) (
        "go" ::= 0) (
        ("$a" ::= V "r" + V "j" ;;
         ASSERT (V "r$b" <=? V "r" + V "j" &&? V "r" + V "j" + 1 <=? V "r$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        CALL "is_dec" [V "y"] ;;
        WHEN (G "ret_is_dec" ==? 0) (
          G "ret_order_names" ::= 1 ;;
          RET) ;;
        "j" ::= BV.add 64 (V "j") 1)) ;;
    ("$a" ::= V "r" + V "j" ;;
     ASSERT (V "r$b" <=? V "r" + V "j" &&? V "r" + V "j" + 1 <=? V "r$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "is_dec" [V "y"] ;;
    WHEN (G "ret_is_dec" !=? 0) (
      G "ret_order_names" ::= -1 ;;
      RET)) (
    WHEN (V "z" !=? 0 &&? BV.ult 64 (V "dp") (V "i")) (
      ("$a" ::= V "l" + V "i" ;;
       ASSERT (V "l$b" <=? V "l" + V "i" &&? V "l" + V "i" + 1 <=? V "l$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      CALL "is_dec" [V "x"] ;;
      "t" ::= G "ret_is_dec" ;;
      WHEN (V "t" ==? 0) (
        ("$a" ::= V "r" + V "i" ;;
         ASSERT (V "r$b" <=? V "r" + V "i" &&? V "r" + V "i" + 1 <=? V "r$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        CALL "is_dec" [V "y"] ;;
        "t" ::= G "ret_is_dec") ;;
      WHEN (V "t" !=? 0) (
        ("$a" ::= V "l" + V "i" ;;
         ASSERT (V "l$b" <=? V "l" + V "i" &&? V "l" + V "i" + 1 <=? V "l$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "r" + V "i" ;;
         ASSERT (V "r$b" <=? V "r" + V "i" &&? V "r" + V "i" + 1 <=? V "r$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "ret_order_names" ::= BV.cast 8 (V "x" - 48) - BV.cast 8 (V "y" - 48) ;;
        RET))) ;;
  ("$a" ::= V "l" + V "i" ;;
   ASSERT (V "l$b" <=? V "l" + V "i" &&? V "l" + V "i" + 1 <=? V "l$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "r" + V "i" ;;
   ASSERT (V "r$b" <=? V "r" + V "i" &&? V "r" + V "i" + 1 <=? V "r$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_order_names" ::= V "x" - V "y" ;;
  RET

def is_decBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57) (
    G "ret_is_dec" ::= 1 ;;
    RET) (
    G "ret_is_dec" ::= 0 ;;
    RET)

def make_textBody : Cmd :=
  CALL "malloc" [BV.add 64 (V "k") 1] ;;
  ("t" ::= G "ret_malloc" + 0 ;;
   "t$b" ::= G "ret_malloc$b" ;;
   "t$e" ::= G "ret_malloc$e") ;;
  WHEN (V "t" ==? 0) (
    (G "ret_make_text" ::= 0 ;;
     G "ret_make_text$b" ::= 0 ;;
     G "ret_make_text$e" ::= 0) ;;
    RET) ;;
  CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "p" + 0, V "p$b", V "p$e", V "k"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "t" + V "k" ;;
   ASSERT (V "t$b" <=? V "t" + V "k" &&? V "t" + V "k" + 1 <=? V "t$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_make_text" ::= V "t" + 0 ;;
   G "ret_make_text$b" ::= V "t$b" ;;
   G "ret_make_text$e" ::= V "t$e") ;;
  RET

/-- An ordering of strings that compares runs of decimal digits by numeric value
(file names with version numbers). The harness: `l = in[0]` (at most
`n - 1`); the left string is `make_text` of the next `l` input bytes, the
right one `make_text` of the rest (both checked for NULL); then one
comparison. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("ret_order_names" : GVar), ("ret_is_dec" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_l" : GVar), ("h_r" : GVar), ("h_a" : GVar), ("h_a$b" : GVar), ("h_a$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar)]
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
    ("main", proc [] ["x", "$a", "$v"] mainBody),
    ("order_names", proc ["l", "l$b", "l$e", "r", "r$b", "r$e"] ["i", "dp", "j", "z", "x", "y", "c", "go", "t", "$a", "$v"] order_namesBody),
    ("is_dec", proc ["c"] ["$a", "$v"] is_decBody),
    ("make_text", proc ["p", "p$b", "p$e", "k"] ["t", "t$b", "t$e", "$a", "$v"] make_textBody)]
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

end LHL.Bench.Memsafe.T605
