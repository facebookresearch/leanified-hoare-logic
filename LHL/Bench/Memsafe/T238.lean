/-
  memsafe benchmark `memsafe_238`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T238Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T238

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
  (CALL "galloc" [3] ;;
   (G "h_set" ::= G "ret_galloc" + 0 ;;
    G "h_set$b" ::= G "ret_galloc$b" ;;
    G "h_set$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 58 ;;
    "$a" ::= G "h_set" + 0 ;;
    ASSERT (G "h_set$b" <=? G "h_set" + 0 &&? G "h_set" + 0 + 1 <=? G "h_set$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 32 ;;
    "$a" ::= G "h_set" + 1 ;;
    ASSERT (G "h_set$b" <=? G "h_set" + 1 &&? G "h_set" + 1 + 1 <=? G "h_set$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_cap" ::= BV.lshr 32 (G "h_c") 2 ;;
    CALL "malloc" [G "h_cap"] ;;
    (G "h_out" ::= G "ret_malloc" + 0 ;;
     G "h_out$b" ::= G "ret_malloc$b" ;;
     G "h_out$e" ::= G "ret_malloc$e") ;;
    CALL "malloc" [8] ;;
    (G "h_len" ::= G "ret_malloc" + 0 ;;
     G "h_len$b" ::= G "ret_malloc$b" ;;
     G "h_len$e" ::= G "ret_malloc$e") ;;
    CALL "malloc" [8] ;;
    (G "h_end" ::= G "ret_malloc" + 0 ;;
     G "h_end$b" ::= G "ret_malloc$b" ;;
     G "h_end$e" ::= G "ret_malloc$e") ;;
    IF (BV.band 32 (G "h_c") 2 !=? 0) (
      G "h_skip" ::= 0 ;;
      G "h_skip$b" ::= 0 ;;
      G "h_skip$e" ::= 0) (
      G "h_skip" ::= G "h_set" + 0 ;;
      G "h_skip$b" ::= G "h_set$b" ;;
      G "h_skip$e" ::= G "h_set$e") ;;
    IF (BV.band 32 (G "h_c") 1 !=? 0) (
      G "h_eo" ::= G "h_end" + 0 ;;
      G "h_eo$b" ::= G "h_end$b" ;;
      G "h_eo$e" ::= G "h_end$e") (
      G "h_eo" ::= 0 ;;
      G "h_eo$b" ::= 0 ;;
      G "h_eo$e" ::= 0) ;;
    G "last_error" ::= 0 ;;
    CALL "from_digits" [(G "h_out" + 0 : Expr), (G "h_out$b" : Expr), (G "h_out$e" : Expr), (G "h_cap" : Expr), (G "$in" + 1 : Expr), (G "$in$b" : Expr), (G "$in$e" : Expr), (BV.sub 64 (G "$n") 1 : Expr), (G "h_skip" + 0 : Expr), (G "h_skip$b" : Expr), (G "h_skip$e" : Expr), (G "h_len" + 0 : Expr), (G "h_len$b" : Expr), (G "h_len$e" : Expr), (G "h_eo" + 0 : Expr), (G "h_eo$b" : Expr), (G "h_eo$e" : Expr)] ;;
    G "h_r" ::= G "ret_from_digits" ;;
    IF (BV.band 32 (G "h_c") 1 !=? 0) (
      ("$a" ::= G "h_end" + 0 ;;
       ASSERT (G "h_end$b" <=? G "h_end" + 0 &&? G "h_end" + 0 + 8 <=? G "h_end$e") ;;
       G "h_e" ::= A "mem" (V "$a") ;;
       G "h_e$b" ::= A "mbase" (V "$a") ;;
       G "h_e$e" ::= A "mend" (V "$a")) ;;
      G "h_off" ::= G "h_e" - (G "$in" + 1)) (
      G "h_off" ::= -1))

def from_digitsBody : Cmd :=
  "w" ::= 0 ;;
  "r" ::= 0 ;;
  "rc" ::= 0 ;;
  "hi" ::= 0 ;;
  "half" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "r" <? V "src_len") (
    ("$a" ::= V "src" + V "r" ;;
     ASSERT (V "src$b" <=? V "src" + V "r" &&? V "src" + V "r" + 1 <=? V "src$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "d" ::= BV.cast 8 (BV.xor 32 (V "c") 48) ;;
    "d0" ::= BV.cast 8 (BV.lshr 32 (BV.sub 32 (V "d") 10) 8) ;;
    "a" ::= BV.cast 8 (BV.sub 32 (BV.band 32 (V "c") (BV.compl 32 32)) 55) ;;
    "a0" ::= BV.cast 8 (BV.lshr 32 (BV.xor 32 (BV.sub 32 (V "a") 10) (BV.sub 32 (V "a") 16)) 8) ;;
    IF (BV.bor 32 (V "d0") (V "a0") ==? 0) (
      IF (V "skip" !=? 0 &&? V "half" ==? 0) (
        CALL "str_find" [V "skip" + 0, V "skip$b", V "skip$e", V "c"] ;;
        IF (G "ret_str_find" !=? 0) ("r" ::= BV.add 64 (V "r") 1) ("go" ::= 0)) (
        "go" ::= 0)) (
      "v" ::= BV.bor 32 (BV.band 32 (V "d0") (V "d")) (BV.band 32 (V "a0") (V "a")) ;;
      IF (V "dst_cap" <=? V "w") (
        "rc" ::= -1 ;;
        G "last_error" ::= 34 ;;
        "go" ::= 0) (
        IF (V "half" ==? 0) (
          "hi" ::= BV.cast 8 (BV.mul 32 (V "v") 16)) (
          ("$v" ::= BV.bor 32 (V "hi") (V "v") ;;
           "$a" ::= V "dst" + V "w" ;;
           ASSERT (V "dst$b" <=? V "dst" + V "w" &&? V "dst" + V "w" + 1 <=? V "dst$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "w" ::= BV.add 64 (V "w") 1) ;;
        "half" ::= BV.cast 8 (BV.compl 32 (V "half")) ;;
        "r" ::= BV.add 64 (V "r") 1))) ;;
  WHEN (V "half" !=? 0) (
    "r" ::= BV.sub 64 (V "r") 1 ;;
    G "last_error" ::= 22 ;;
    "rc" ::= -1) ;;
  WHEN (V "rc" !=? 0) ("w" ::= 0) ;;
  IF (V "end_out" !=? 0) (
    ("t" ::= V "src" + V "r" ;;
     "t$b" ::= V "src$b" ;;
     "t$e" ::= V "src$e") ;;
    "$v" ::= V "t" ;;
    "$a" ::= V "end_out" + 0 ;;
    ASSERT (V "end_out$b" <=? V "end_out" + 0 &&? V "end_out" + 0 + 8 <=? V "end_out$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
    "mend"⟦V "$a"⟧ ::= V "t$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) (
    WHEN (V "r" !=? V "src_len") (
      G "last_error" ::= 22 ;;
      "rc" ::= -1)) ;;
  WHEN (V "len_out" !=? 0) (
    "$v" ::= V "w" ;;
    "$a" ::= V "len_out" + 0 ;;
    ASSERT (V "len_out$b" <=? V "len_out" + 0 &&? V "len_out" + 0 + 8 <=? V "len_out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  G "ret_from_digits" ::= V "rc" ;;
  RET

def str_findBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  (G "ret_str_find" ::= 0 ;;
   G "ret_str_find$b" ::= 0 ;;
   G "ret_str_find$e" ::= 0) ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? BV.cast 8 (V "ch")) (
      (G "ret_str_find" ::= V "s" + V "i" ;;
       G "ret_str_find$b" ::= V "s$b" ;;
       G "ret_str_find$e" ::= V "s$e") ;;
      "go" ::= 0) (
      IF (V "x" ==? 0) ("go" ::= 0) ("i" ::= V "i" + 1)))

def check_modeBody : Cmd :=
  WHEN (BV.band 32 (V "mode") (BV.compl 32 6) !=? 1) STOP

/-- Text of base-16 digit pairs to bytes, with an optional set of characters to
skip between pairs. The first input byte `c` configures the call: the output
holds `c >> 2` bytes, the skip set is the constant text `": "` unless `c & 2`
(then none), and the end position is asked for when `c & 1`. The rest of the
input is the text. Every out-parameter is its own heap object. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_str_find" : GVar), ("ret_str_find$b" : GVar), ("ret_str_find$e" : GVar), ("last_error" : GVar), ("ret_from_digits" : GVar), ("h_short" : GVar), ("h_c" : GVar), ("h_cap" : GVar), ("h_r" : GVar), ("h_off" : GVar), ("h_set" : GVar), ("h_set$b" : GVar), ("h_set$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_len" : GVar), ("h_len$b" : GVar), ("h_len$e" : GVar), ("h_end" : GVar), ("h_end$b" : GVar), ("h_end$e" : GVar), ("h_skip" : GVar), ("h_skip$b" : GVar), ("h_skip$e" : GVar), ("h_eo" : GVar), ("h_eo$b" : GVar), ("h_eo$e" : GVar), ("h_e" : GVar), ("h_e$b" : GVar), ("h_e$e" : GVar)]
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
    ("from_digits", proc [("dst" : Var), ("dst$b" : Var), ("dst$e" : Var), ("dst_cap" : Var), ("src" : Var), ("src$b" : Var), ("src$e" : Var), ("src_len" : Var), ("skip" : Var), ("skip$b" : Var), ("skip$e" : Var), ("len_out" : Var), ("len_out$b" : Var), ("len_out$e" : Var), ("end_out" : Var), ("end_out$b" : Var), ("end_out$e" : Var)] [("w" : Var), ("r" : Var), ("rc" : Var), ("c" : Var), ("hi" : Var), ("a0" : Var), ("a" : Var), ("d0" : Var), ("d" : Var), ("v" : Var), ("half" : Var), ("go" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("$a" : Var), ("$v" : Var)] from_digitsBody),
    ("str_find", proc ["s", "s$b", "s$e", "ch"] ["i", "x", "go", "$a", "$v"] str_findBody),
    ("check_mode", proc ["mode"] ["$a", "$v"] check_modeBody)]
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

end LHL.Bench.Memsafe.T238
