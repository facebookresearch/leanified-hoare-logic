/-
  memsafe benchmark `memsafe_7786`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T7786Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND BSD-2-Clause AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T7786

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
  IF (G "$n" <? 2) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_k" ::= V "x" % 48 ;;
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "l" ::= V "x" % 8 ;;
    WHEN (G "$n" - 2 <? V "l") ("l" ::= G "$n" - 2) ;;
    CALL "make_text" [G "$in" + 2, G "$in$b", G "$in$e", V "l"] ;;
    (G "h_c" ::= G "ret_make_text" + 0 ;;
     G "h_c$b" ::= G "ret_make_text$b" ;;
     G "h_c$e" ::= G "ret_make_text$e") ;;
    CALL "make_text" [G "$in" + (2 + V "l"), G "$in$b", G "$in$e", G "$n" - 2 - V "l"] ;;
    (G "h_s" ::= G "ret_make_text" + 0 ;;
     G "h_s$b" ::= G "ret_make_text$b" ;;
     G "h_s$e" ::= G "ret_make_text$e") ;;
    IF (G "h_c" ==? 0 ||? G "h_s" ==? 0) (
      G "h_nomem" ::= 1) (
      CALL "seek_sub_n" [G "h_s" + 0, G "h_s$b", G "h_s$e", G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_k"] ;;
      IF (G "ret_seek_sub_n" ==? 0) (
        G "h_r" ::= -1) (
        G "h_r" ::= G "ret_seek_sub_n" - G "h_s")))

def seek_sub_nBody : Cmd :=
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 1 <=? V "f$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("f" ::= V "f" + 1 ;;
   "f$b" ::= V "f$b" ;;
   "f$e" ::= V "f$e") ;;
  WHEN (V "c" !=? 0) (
    CALL "strlen" [V "f" + 0, V "f$b", V "f$e"] ;;
    "len" ::= G "ret_strlen" ;;
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1) (
      "in" ::= 1 ;;
      WHILE (V "in" ==? 1) (
        "t" ::= V "n" ;;
        "n" ::= BV.sub 64 (V "n") 1 ;;
        WHEN (V "t" <? 1) (
          (G "ret_seek_sub_n" ::= 0 ;;
           G "ret_seek_sub_n$b" ::= 0 ;;
           G "ret_seek_sub_n$e" ::= 0) ;;
          RET) ;;
        ("$a" ::= V "s" + 0 ;;
         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
         "sc" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("s" ::= V "s" + 1 ;;
         "s$b" ::= V "s$b" ;;
         "s$e" ::= V "s$e") ;;
        WHEN (V "sc" ==? 0) (
          (G "ret_seek_sub_n" ::= 0 ;;
           G "ret_seek_sub_n$b" ::= 0 ;;
           G "ret_seek_sub_n$e" ::= 0) ;;
          RET) ;;
        WHEN (V "sc" ==? V "c") ("in" ::= 0)) ;;
      WHEN (V "n" <? V "len") (
        (G "ret_seek_sub_n" ::= 0 ;;
         G "ret_seek_sub_n$b" ::= 0 ;;
         G "ret_seek_sub_n$e" ::= 0) ;;
        RET) ;;
      CALL "text_order_n" [V "s" + 0, V "s$b", V "s$e", V "f" + 0, V "f$b", V "f$e", V "len"] ;;
      WHEN (G "ret_text_order_n" ==? 0) ("go" ::= 0)) ;;
    "s" ::= V "s" + -1 ;;
    "s$b" ::= V "s$b" ;;
    "s$e" ::= V "s$e") ;;
  (G "ret_seek_sub_n" ::= V "s" + 0 ;;
   G "ret_seek_sub_n$b" ::= V "s$b" ;;
   G "ret_seek_sub_n$e" ::= V "s$e") ;;
  RET

def text_order_nBody : Cmd :=
  WHILE (V "n" !=? 0) (
    ("$a" ::= V "a" + 0 ;;
     ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 1 <=? V "a$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "b" + 0 ;;
     ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 1 <=? V "b$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "x" !=? V "y") (
      G "ret_text_order_n" ::= V "x" - V "y" ;;
      RET) ;;
    WHEN (V "x" ==? 0) (
      G "ret_text_order_n" ::= 0 ;;
      RET) ;;
    ("a" ::= V "a" + 1 ;;
     "a$b" ::= V "a$b" ;;
     "a$e" ::= V "a$e") ;;
    ("b" ::= V "b" + 1 ;;
     "b$b" ::= V "b$b" ;;
     "b$e" ::= V "b$e") ;;
    "n" ::= BV.sub 64 (V "n") 1) ;;
  G "ret_text_order_n" ::= 0 ;;
  RET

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

/-- Locating a string inside the first bytes of another (`seek_sub_n`). The
harness: a bound `in[0] % 48` and a needle length `in[1] % 8` (at most the
input left); the needle and the haystack 0-terminated copies of the next
bytes and of the rest; then one call, the match's offset in the haystack (or
-1) kept. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_seek_sub_n" : GVar), ("ret_seek_sub_n$b" : GVar), ("ret_seek_sub_n$e" : GVar), ("ret_digit_char" : GVar), ("ret_hex_char" : GVar), ("ret_upper_char" : GVar), ("ret_graph_char" : GVar), ("ret_ascii_char" : GVar), ("ret_lower_of" : GVar), ("ret_text_order" : GVar), ("ret_text_order_n" : GVar), ("last_err" : GVar), ("ret_seek_char" : GVar), ("ret_seek_char$b" : GVar), ("ret_seek_char$e" : GVar), ("ret_grow_array" : GVar), ("ret_grow_array$b" : GVar), ("ret_grow_array$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("ret_star_buf" : GVar), ("ret_star_buf$b" : GVar), ("ret_star_buf$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar), ("h_d" : GVar), ("h_d$b" : GVar), ("h_d$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_r" : GVar), ("h_k" : GVar), ("h_a" : GVar), ("h_x" : GVar)]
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
    ("main", proc [] ["x", "l", "$a", "$v"] mainBody),
    ("seek_sub_n", proc ["s", "s$b", "s$e", "f", "f$b", "f$e", "n"] ["c", "sc", "len", "t", "go", "in", "$a", "$v"] seek_sub_nBody),
    ("text_order_n", proc ["a", "a$b", "a$e", "b", "b$b", "b$e", "n"] ["x", "y", "$a", "$v"] text_order_nBody),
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

end LHL.Bench.Memsafe.T7786
