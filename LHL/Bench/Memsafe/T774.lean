/-
  memsafe benchmark `memsafe_774`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T774Wf.lean`.

  SPDX-License-Identifier: Apache-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T774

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
  "$sp" ::= G "stk_top" ;;
  ((G "$in" ::= 1 ;;
    G "$in$b" ::= 1 ;;
    G "$in$e" ::= 1 + G "$n" ;;
    G "heap_top" ::= (1 + G "$n" + 16) / 16 * 16 ;;
    G "stk_top" ::= G "mem_cap") ;;
   IF (G "$n" ==? 0) (
     G "h_stage" ::= 0) (
     "m" ::= G "$n" - 1 ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "md" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "md" % 2 !=? 0) (
       G "h_stage" ::= 1 ;;
       (CALL "malloc" [3 * (V "m" / 4)] ;;
        G "h_out" ::= G "ret_malloc" + 0 ;;
        G "h_out$b" ::= G "ret_malloc$b" ;;
        G "h_out$e" ::= G "ret_malloc$e") ;;
       CALL "dec_block" [G "h_out" + 0, G "h_out$b", G "h_out$e", G "$in" + 1, G "$in$b", G "$in$e", V "m"] ;;
       G "h_d" ::= G "ret_dec_block") (
       G "h_stage" ::= 2 ;;
       (CALL "alloca" [8] ;;
        G "h_mlp" ::= G "ret_alloca" + 0 ;;
        G "h_mlp$b" ::= G "ret_alloca$b" ;;
        G "h_mlp$e" ::= G "ret_alloca$e") ;;
       CALL "dec_len" [G "h_mlp" + 0, G "h_mlp$b", G "h_mlp$e", V "m"] ;;
       G "h_r" ::= G "ret_dec_len" ;;
       IF (G "h_r" !=? 0) (
         "$a" ::= G "h_mlp" + 0 ;;
         ASSERT (G "h_mlp$b" <=? G "h_mlp" + 0 &&? G "h_mlp" + 0 + 8 <=? G "h_mlp$e") ;;
         G "h_cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) (
         G "h_cap" ::= V "m") ;;
       ("$a" ::= G "$in" + 0 ;;
        ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
        "md" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "md" / 2 % 4 !=? 0 &&? G "h_cap" >? 0) (G "h_cap" ::= G "h_cap" - 1) ;;
       (CALL "malloc" [G "h_cap"] ;;
        G "h_out" ::= G "ret_malloc" + 0 ;;
        G "h_out$b" ::= G "ret_malloc$b" ;;
        G "h_out$e" ::= G "ret_malloc$e") ;;
       (CALL "alloca" [8] ;;
        G "h_olp" ::= G "ret_alloca" + 0 ;;
        G "h_olp$b" ::= G "ret_alloca$b" ;;
        G "h_olp$e" ::= G "ret_alloca$e") ;;
       CALL "dec_strict" [G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_olp" + 0, G "h_olp$b", G "h_olp$e", G "h_cap", G "$in" + 1, G "$in$b", G "$in$e", V "m"] ;;
       G "h_r2" ::= G "ret_dec_strict"))) ;;
  G "stk_top" ::= V "$sp"

def dec_blockBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("go" ::= 1 ;;
   WHILE (V "go" ==? 1 &&? V "n" >? 0) (
     ("$a" ::= V "src" + 0 ;;
      ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "x" !=? 32) (
       ("$a" ::= V "src" + 0 ;;
        ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "x" !=? 9) ("go" ::= 0)) ;;
     WHEN (V "go" ==? 1) (
       ("src" ::= V "src" + 1 ;;
        "src$b" ::= V "src$b" ;;
        "src$e" ::= V "src$e") ;;
       "n" ::= BV.sub 64 (V "n") 1)) ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1 &&? V "n" >? 0) (
     ("$a" ::= V "src" + BV.sub 64 (V "n") 1 ;;
      ASSERT (V "src$b" <=? V "src" + BV.sub 64 (V "n") 1 &&? V "src" + BV.sub 64 (V "n") 1 + 1 <=? V "src$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 32 ||? V "x" ==? 9 ||? V "x" ==? 13 ||? V "x" ==? 10) (
       "n" ::= BV.sub 64 (V "n") 1) (
       "go" ::= 0)) ;;
   (CALL "alloca" [8] ;;
    "dp" ::= G "ret_alloca" + 0 ;;
    "dp$b" ::= G "ret_alloca$b" ;;
    "dp$e" ::= G "ret_alloca$e") ;;
   CALL "dec_len" [V "dp" + 0, V "dp$b", V "dp$e", V "n"] ;;
   WHEN (G "ret_dec_len" ==? 0) (
     G "ret_dec_block" ::= -1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "dp" + 0 ;;
    ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 8 <=? V "dp$e") ;;
    "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "dl" >? 2147483647) (
     G "ret_dec_block" ::= -1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "dp" + 0 ;;
    ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 8 <=? V "dp$e") ;;
    "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   CALL "dec_strict" [V "dst" + 0, V "dst$b", V "dst$e", V "dp" + 0, V "dp$b", V "dp$e", V "dl", V "src" + 0, V "src$b", V "src$e", V "n"] ;;
   WHEN (G "ret_dec_strict" ==? 0) (
     G "ret_dec_block" ::= -1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "dp" + 0 ;;
    ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 8 <=? V "dp$e") ;;
    "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHILE (BV.urem 64 (V "dl") 3 !=? 0) (
     ("$a" ::= V "dp" + 0 ;;
      ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 8 <=? V "dp$e") ;;
      "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     ("$v" ::= BV.add 64 (V "dl") 1 ;;
      "$a" ::= V "dp" + 0 ;;
      ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 8 <=? V "dp$e") ;;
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
      "$a" ::= V "dst" + V "dl" ;;
      ASSERT (V "dst$b" <=? V "dst" + V "dl" &&? V "dst" + V "dl" + 1 <=? V "dst$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "$a" ::= V "dp" + 0 ;;
     ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 8 <=? V "dp$e") ;;
     "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "dp" + 0 ;;
    ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 8 <=? V "dp$e") ;;
    "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ASSERT (V "dl" <=? 2147483647) ;;
   ("$a" ::= V "dp" + 0 ;;
    ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 8 <=? V "dp$e") ;;
    "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   G "ret_dec_block" ::= V "dl" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def dec_lenBody : Cmd :=
  WHEN (BV.urem 64 (V "len") 4 !=? 0) (
    G "ret_dec_len" ::= 0 ;;
    RET) ;;
  ("$v" ::= BV.mul 64 (BV.udiv 64 (V "len") 4) 3 ;;
   "$a" ::= V "out" + 0 ;;
   ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_dec_len" ::= 1 ;;
  RET

def dec_strictBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("$v" ::= 0 ;;
    "$a" ::= V "ol" + 0 ;;
    ASSERT (V "ol$b" <=? V "ol" + 0 &&? V "ol" + 0 + 8 <=? V "ol$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   WHEN (BV.urem 64 (V "n") 4 !=? 0) (
     G "ret_dec_strict" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "alloca" [8] ;;
    "mp" ::= G "ret_alloca" + 0 ;;
    "mp$b" ::= G "ret_alloca$b" ;;
    "mp$e" ::= G "ret_alloca$e") ;;
   CALL "dec_len" [V "mp" + 0, V "mp$b", V "mp$e", V "n"] ;;
   WHEN (G "ret_dec_len" ==? 0) (
     G "ret_dec_strict" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "mp" + 0 ;;
    ASSERT (V "mp$b" <=? V "mp" + 0 &&? V "mp" + 0 + 8 <=? V "mp$e") ;;
    "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "cap" <? V "m") (
     G "ret_dec_strict" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "bo" ::= 0 ;;
   (CALL "alloca" [8] ;;
    "np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "n") (
     CALL "quad" [V "out" + 0, V "out$b", V "out$e", V "np" + 0, V "np$b", V "np$e", V "src" + V "i", V "src$b", V "src$e"] ;;
     WHEN (G "ret_quad" ==? 0) (
       G "ret_dec_strict" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "np" + 0 ;;
      ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 8 <=? V "np$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "bo" ::= BV.add 64 (V "bo") (V "k") ;;
     ("$a" ::= V "np" + 0 ;;
      ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 8 <=? V "np$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     ("out" ::= V "out" + V "k" ;;
      "out$b" ::= V "out$b" ;;
      "out$e" ::= V "out$e") ;;
     ("$a" ::= V "np" + 0 ;;
      ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 8 <=? V "np$e") ;;
      "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "k" !=? 3 &&? V "i" !=? BV.sub 64 (V "n") 4) (
       G "ret_dec_strict" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "i" ::= BV.add 64 (V "i") 4) ;;
   ("$v" ::= V "bo" ;;
    "$a" ::= V "ol" + 0 ;;
    ASSERT (V "ol$b" <=? V "ol" + 0 &&? V "ol" + 0 + 8 <=? V "ol$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_dec_strict" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def quadBody : Cmd :=
  ("$a" ::= V "src" + 0 ;;
   ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  CALL "from_char" [V "x"] ;;
  "a" ::= G "ret_from_char" ;;
  ("$a" ::= V "src" + 1 ;;
   ASSERT (V "src$b" <=? V "src" + 1 &&? V "src" + 1 + 1 <=? V "src$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  CALL "from_char" [V "x"] ;;
  "b" ::= G "ret_from_char" ;;
  ("$a" ::= V "src" + 2 ;;
   ASSERT (V "src$b" <=? V "src" + 2 &&? V "src" + 2 + 1 <=? V "src$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  CALL "from_char" [V "x"] ;;
  "c" ::= G "ret_from_char" ;;
  ("$a" ::= V "src" + 3 ;;
   ASSERT (V "src$b" <=? V "src" + 3 &&? V "src" + 3 + 1 <=? V "src$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  CALL "from_char" [V "x"] ;;
  "d" ::= G "ret_from_char" ;;
  WHEN (V "a" ==? 255 ||? V "b" ==? 255 ||? V "c" ==? 255 ||? V "d" ==? 255) (
    G "ret_quad" ::= 0 ;;
    RET) ;;
  "v" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (V "a") 18) (BV.shl 32 (V "b") 12)) (BV.bor 32 (BV.shl 32 (V "c") 6) (V "d")) ;;
  "pp" ::= 0 ;;
  ("$a" ::= V "src" + 0 ;;
   ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 61) ("pp" ::= V "pp" + 8) ;;
  ("$a" ::= V "src" + 1 ;;
   ASSERT (V "src$b" <=? V "src" + 1 &&? V "src" + 1 + 1 <=? V "src$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 61) ("pp" ::= V "pp" + 4) ;;
  ("$a" ::= V "src" + 2 ;;
   ASSERT (V "src$b" <=? V "src" + 2 &&? V "src" + 2 + 1 <=? V "src$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 61) ("pp" ::= V "pp" + 2) ;;
  ("$a" ::= V "src" + 3 ;;
   ASSERT (V "src$b" <=? V "src" + 3 &&? V "src" + 3 + 1 <=? V "src$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 61) ("pp" ::= V "pp" + 1) ;;
  IF (V "pp" ==? 0) (
    ("$v" ::= 3 ;;
     "$a" ::= V "nb" + 0 ;;
     ASSERT (V "nb$b" <=? V "nb" + 0 &&? V "nb" + 0 + 8 <=? V "nb$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= BV.lshr 32 (V "v") 16 ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= BV.lshr 32 (V "v") 8 ;;
     "$a" ::= V "out" + 1 ;;
     ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "$v" ::= V "v" ;;
    "$a" ::= V "out" + 2 ;;
    ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) (
    IF (V "pp" ==? 1) (
      ("$v" ::= 2 ;;
       "$a" ::= V "nb" + 0 ;;
       ASSERT (V "nb$b" <=? V "nb" + 0 &&? V "nb" + 0 + 8 <=? V "nb$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$v" ::= BV.lshr 32 (V "v") 16 ;;
       "$a" ::= V "out" + 0 ;;
       ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "$v" ::= BV.lshr 32 (V "v") 8 ;;
      "$a" ::= V "out" + 1 ;;
      ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      IF (V "pp" ==? 3) (
        ("$v" ::= 1 ;;
         "$a" ::= V "nb" + 0 ;;
         ASSERT (V "nb$b" <=? V "nb" + 0 &&? V "nb" + 0 + 8 <=? V "nb$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        "$v" ::= BV.lshr 32 (V "v") 16 ;;
        "$a" ::= V "out" + 0 ;;
        ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        G "ret_quad" ::= 0 ;;
        RET))) ;;
  G "ret_quad" ::= 1 ;;
  RET

def from_charBody : Cmd :=
  CALL "in_range" [V "a", 65, 90] ;;
  "up" ::= G "ret_in_range" ;;
  CALL "in_range" [V "a", 97, 122] ;;
  "lo" ::= G "ret_in_range" ;;
  CALL "in_range" [V "a", 48, 57] ;;
  "dg" ::= G "ret_in_range" ;;
  "pl" ::= BV.cast 8 (BV.sub 64 0 (BV.lshr 64 (BV.band 64 (BV.compl 64 (BV.xor 64 (V "a") 43)) (BV.sub 64 (BV.xor 64 (V "a") 43) 1)) 63)) ;;
  "sl" ::= BV.cast 8 (BV.sub 64 0 (BV.lshr 64 (BV.band 64 (BV.compl 64 (BV.xor 64 (V "a") 47)) (BV.sub 64 (BV.xor 64 (V "a") 47) 1)) 63)) ;;
  "eq" ::= BV.cast 8 (BV.sub 64 0 (BV.lshr 64 (BV.band 64 (BV.compl 64 (BV.xor 64 (V "a") 61)) (BV.sub 64 (BV.xor 64 (V "a") 61) 1)) 63)) ;;
  "r" ::= 0 ;;
  "r" ::= BV.bor 8 (V "r") (BV.band 8 (V "up") (V "a" - 65)) ;;
  "r" ::= BV.bor 8 (V "r") (BV.band 8 (V "lo") (V "a" - 97 + 26)) ;;
  "r" ::= BV.bor 8 (V "r") (BV.band 8 (V "dg") (V "a" - 48 + 52)) ;;
  "r" ::= BV.bor 8 (V "r") (BV.band 8 (V "pl") 62) ;;
  "r" ::= BV.bor 8 (V "r") (BV.band 8 (V "sl") 63) ;;
  "ok" ::= BV.bor 8 (BV.bor 8 (BV.bor 8 (V "up") (V "lo")) (BV.bor 8 (V "dg") (V "pl"))) (BV.bor 8 (V "sl") (V "eq")) ;;
  "r" ::= BV.bor 8 (V "r") (BV.compl 8 (V "ok")) ;;
  G "ret_from_char" ::= V "r" ;;
  RET

def in_rangeBody : Cmd :=
  "a" ::= BV.sub 8 (V "a") (V "lo") ;;
  CALL "lt_b" [V "a", BV.cast 8 (V "hi" - V "lo" + 1)] ;;
  G "ret_in_range" ::= G "ret_lt_b" ;;
  RET

def lt_bBody : Cmd :=
  G "ret_lt_b" ::= BV.cast 8 (BV.sub 64 0 (BV.lshr 64 (BV.sub 64 (V "a") (V "b")) 63)) ;;
  RET

/-- The first input byte selects the mode, the rest is 6-bit text. Bit 0 set: the lenient decoder (white space trimmed)
into a heap buffer of `3 (m / 4)` bytes, `m` the text length. Otherwise the
strict decoder into a heap buffer of `cap` bytes, `cap` the largest decoding
of the text (the text length when that is undefined), one less when bit 1 or
bit 2 of the mode is set. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_dec_block" : GVar), ("ret_dec_len" : GVar), ("ret_dec_strict" : GVar), ("ret_quad" : GVar), ("ret_from_char" : GVar), ("ret_in_range" : GVar), ("ret_lt_b" : GVar), ("h_stage" : GVar), ("h_d" : GVar), ("h_r" : GVar), ("h_cap" : GVar), ("h_r2" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_mlp" : GVar), ("h_mlp$b" : GVar), ("h_mlp$e" : GVar), ("h_olp" : GVar), ("h_olp$b" : GVar), ("h_olp$e" : GVar)]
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
    (("main", proc [] ["md", "m", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("dec_block", proc ["dst", "dst$b", "dst$e", "src", "src$b", "src$e", "n"] ["dp", "dp$b", "dp$e", "go", "x", "dl", "$a", "$v", "$sp"] dec_blockBody) : PName × Proc),
    (("dec_len", proc ["out", "out$b", "out$e", "len"] ["$a", "$v"] dec_lenBody) : PName × Proc),
    (("dec_strict", proc ["out", "out$b", "out$e", "ol", "ol$b", "ol$e", "cap", "src", "src$b", "src$e", "n"] ["mp", "mp$b", "mp$e", "np", "np$b", "np$e", "m", "i", "bo", "k", "$a", "$v", "$sp"] dec_strictBody) : PName × Proc),
    (("quad", proc ["out", "out$b", "out$e", "nb", "nb$b", "nb$e", "src", "src$b", "src$e"] ["a", "b", "c", "d", "v", "pp", "x", "$a", "$v"] quadBody) : PName × Proc),
    (("from_char", proc ["a"] ["up", "lo", "dg", "pl", "sl", "eq", "r", "ok", "$a", "$v"] from_charBody) : PName × Proc),
    (("in_range", proc ["a", "lo", "hi"] ["$a", "$v"] in_rangeBody) : PName × Proc),
    (("lt_b", proc ["a", "b"] ["$a", "$v"] lt_bBody) : PName × Proc)]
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

/-- The harness's further assumption on the entry state (the API's
documented precondition, or room for what the harness allocates). -/
def contract : Assn := fun σ =>
  1 + 2 * σ.gv "$n" + 4096 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T774
