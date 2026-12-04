/-
  memsafe benchmark `memsafe_432`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T432Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T432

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
   (CALL "galloc" [4] ;;
    (G "g_bullets" ::= G "ret_galloc" + 0 ;;
     G "g_bullets$b" ::= G "ret_galloc$b" ;;
     G "g_bullets$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 45 ;;
     "$a" ::= G "g_bullets" + 0 ;;
     ASSERT (G "g_bullets$b" <=? G "g_bullets" + 0 &&? G "g_bullets" + 0 + 1 <=? G "g_bullets$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 43 ;;
     "$a" ::= G "g_bullets" + 1 ;;
     ASSERT (G "g_bullets$b" <=? G "g_bullets" + 1 &&? G "g_bullets" + 1 + 1 <=? G "g_bullets$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 42 ;;
     "$a" ::= G "g_bullets" + 2 ;;
     ASSERT (G "g_bullets$b" <=? G "g_bullets" + 2 &&? G "g_bullets" + 2 + 1 <=? G "g_bullets$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "calloc" [1, 584] ;;
    (G "h_cx" ::= G "ret_calloc" + 0 ;;
     G "h_cx$b" ::= G "ret_calloc$b" ;;
     G "h_cx$e" ::= G "ret_calloc$e") ;;
    ("$v" ::= G "$in" ;;
     "$a" ::= G "h_cx" + 0 ;;
     ASSERT (G "h_cx$b" <=? G "h_cx" + 0 &&? G "h_cx" + 0 + 8 <=? G "h_cx$e") ;;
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
    ("$v" ::= G "$n" ;;
     "$a" ::= G "h_cx" + 8 ;;
     ASSERT (G "h_cx$b" <=? G "h_cx" + 8 &&? G "h_cx" + 8 + 4 <=? G "h_cx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "$v" ::= 0 ;;
    "$a" ::= G "h_cx" + 20 ;;
    ASSERT (G "h_cx$b" <=? G "h_cx" + 20 &&? G "h_cx" + 20 + 4 <=? G "h_cx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 4 ;;
    "$a" ::= G "h_cx" + 560 ;;
    ASSERT (G "h_cx$b" <=? G "h_cx" + 560 &&? G "h_cx" + 560 + 4 <=? G "h_cx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "alloca" [24] ;;
   (G "h_box" ::= G "ret_alloca" + 0 ;;
    G "h_box$b" ::= G "ret_alloca$b" ;;
    G "h_box$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    G "h_o" ::= G "ret_alloca" + 0 ;;
    G "h_o$b" ::= G "ret_alloca$b" ;;
    G "h_o$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    G "h_o2" ::= G "ret_alloca" + 0 ;;
    G "h_o2$b" ::= G "ret_alloca$b" ;;
    G "h_o2$e" ::= G "ret_alloca$e") ;;
   CALL "memset" [G "h_box" + 0, G "h_box$b", G "h_box$e", 0, 24] ;;
   G "h_off" ::= 0 ;;
   WHILE (G "h_off" <? G "$n") (
     (G "h_tot" ::= 0 ;;
      CALL "lead_width" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_tot", G "h_off", G "h_o" + 0, G "h_o$b", G "h_o$e"] ;;
      G "h_w" ::= G "ret_lead_width" ;;
      G "h_count" ::= BV.add 32 (G "h_count") 1 ;;
      G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_w")) ;;
      ("$a" ::= G "h_o" + 0 ;;
       ASSERT (G "h_o$b" <=? G "h_o" + 0 &&? G "h_o" + 0 + 4 <=? G "h_o$e") ;;
       G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_e")) ;;
      G "h_go" ::= 1 ;;
      WHILE (G "h_go" ==? 1) (
        ("$a" ::= G "h_o" + 0 ;;
         ASSERT (G "h_o$b" <=? G "h_o" + 0 &&? G "h_o" + 0 + 4 <=? G "h_o$e") ;;
         G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        CALL "nest_sign" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_w", G "h_e", G "h_o2" + 0, G "h_o2$b", G "h_o2$e", G "h_box" + 0, G "h_box$b", G "h_box$e"] ;;
        IF (G "ret_nest_sign" !=? 0) (
          G "h_count" ::= BV.add 32 (G "h_count") 1 ;;
          ("$a" ::= G "h_o2" + 0 ;;
           ASSERT (G "h_o2$b" <=? G "h_o2" + 0 &&? G "h_o2" + 0 + 4 <=? G "h_o2$e") ;;
           G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_e")) ;;
          ("$a" ::= G "h_box" + 0 ;;
           ASSERT (G "h_box$b" <=? G "h_box" + 0 &&? G "h_box" + 0 + 1 <=? G "h_box$e") ;;
           G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
          G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
          ("$a" ::= G "h_box" + 4 ;;
           ASSERT (G "h_box$b" <=? G "h_box" + 4 &&? G "h_box" + 4 + 4 <=? G "h_box$e") ;;
           G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
          ("$a" ::= G "h_box" + 8 ;;
           ASSERT (G "h_box$b" <=? G "h_box" + 8 &&? G "h_box" + 8 + 4 <=? G "h_box$e") ;;
           G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
          ("$a" ::= G "h_box" + 12 ;;
           ASSERT (G "h_box$b" <=? G "h_box" + 12 &&? G "h_box" + 12 + 4 <=? G "h_box$e") ;;
           G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
          ("$a" ::= G "h_box" + 12 ;;
           ASSERT (G "h_box$b" <=? G "h_box" + 12 &&? G "h_box" + 12 + 4 <=? G "h_box$e") ;;
           G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          ("$a" ::= G "h_box" + 8 ;;
           ASSERT (G "h_box$b" <=? G "h_box" + 8 &&? G "h_box" + 8 + 4 <=? G "h_box$e") ;;
           G "h_d" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          G "h_tot" ::= BV.add 32 (G "h_tot") (BV.sub 32 (G "h_c") (G "h_d")) ;;
          ("$a" ::= G "h_o2" + 0 ;;
           ASSERT (G "h_o2$b" <=? G "h_o2" + 0 &&? G "h_o2" + 0 + 4 <=? G "h_o2$e") ;;
           G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          CALL "lead_width" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_tot", G "h_e", G "h_o" + 0, G "h_o$b", G "h_o$e"] ;;
          G "h_w" ::= G "ret_lead_width" ;;
          G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_w")) ;;
          ("$a" ::= G "h_o" + 0 ;;
           ASSERT (G "h_o$b" <=? G "h_o" + 0 &&? G "h_o" + 0 + 4 <=? G "h_o$e") ;;
           G "h_e" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_e"))) (
          G "h_go" ::= 0))) ;;
     CALL "row_end" [G "h_off"] ;;
     G "h_off" ::= G "ret_row_end" + 1)) ;;
  G "stk_top" ::= V "$sp"

def lead_widthBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "o" ::= V "first" ;;
  "w" ::= V "base_w" ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? V "tsz") (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" ==? 32 ||? V "a" ==? 9) (
        ("$a" ::= V "txt" + V "o" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "a" ==? 9) (
          "w" ::= BV.band 32 (BV.add 32 (V "w") 4) 4294967292) (
          "w" ::= BV.add 32 (V "w") 1) ;;
        "o" ::= BV.add 32 (V "o") 1) (
        "go" ::= 0)) (
      "go" ::= 0)) ;;
  ("$v" ::= V "o" ;;
   "$a" ::= V "p_stop" + 0 ;;
   ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_lead_width" ::= BV.sub 32 (V "w") (V "base_w") ;;
  RET

def nest_signBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "o" ::= V "first" ;;
  WHEN (V "tsz" <=? V "o") (
    G "ret_nest_sign" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "cx" + 560 ;;
   ASSERT (V "cx$b" <=? V "cx" + 560 &&? V "cx" + 560 + 4 <=? V "cx$e") ;;
   "thr" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "thr" <=? V "w") (
    G "ret_nest_sign" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "txt" + V "o" ;;
   ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "a" ==? 62) (
    "o" ::= BV.add 32 (V "o") 1 ;;
    ("$v" ::= 62 ;;
     "$a" ::= V "box" + 0 ;;
     ASSERT (V "box$b" <=? V "box" + 0 &&? V "box" + 0 + 1 <=? V "box$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "box" + 1 ;;
     ASSERT (V "box$b" <=? V "box" + 1 &&? V "box" + 1 + 1 <=? V "box$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "box" + 2 ;;
     ASSERT (V "box$b" <=? V "box" + 2 &&? V "box" + 2 + 1 <=? V "box$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= V "w" ;;
     "$a" ::= V "box" + 8 ;;
     ASSERT (V "box$b" <=? V "box" + 8 &&? V "box" + 8 + 4 <=? V "box$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= BV.add 32 (V "w") 1 ;;
     "$a" ::= V "box" + 12 ;;
     ASSERT (V "box$b" <=? V "box" + 12 &&? V "box" + 12 + 4 <=? V "box$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= V "o" ;;
     "$a" ::= V "p_stop" + 0 ;;
     ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_nest_sign" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "txt" + V "o" ;;
   ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("hit" ::= 0 ;;
   WHEN (V "a" !=? 0) (
     CALL "find_char" [G "g_bullets" + 0, G "g_bullets$b", G "g_bullets$e", V "a"] ;;
     WHEN (G "ret_find_char" !=? 0) ("hit" ::= 1))) ;;
  WHEN (V "hit" ==? 1) (
    IF (V "tsz" <=? BV.add 32 (V "o") 1) (
      "ok" ::= 1) (
      ("$a" ::= V "txt" + BV.add 32 (V "o") 1 ;;
       ASSERT (V "txt$b" <=? V "txt" + BV.add 32 (V "o") 1 &&? V "txt" + BV.add 32 (V "o") 1 + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" ==? 32 ||? V "a" ==? 9) (
        "ok" ::= 1) (
        ("$a" ::= V "txt" + BV.add 32 (V "o") 1 ;;
         ASSERT (V "txt$b" <=? V "txt" + BV.add 32 (V "o") 1 &&? V "txt" + BV.add 32 (V "o") 1 + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "a" ==? 13 ||? V "a" ==? 10) ("ok" ::= 1) ("ok" ::= 0))) ;;
    WHEN (V "ok" ==? 1) (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "a" ;;
       "$a" ::= V "box" + 0 ;;
       ASSERT (V "box$b" <=? V "box" + 0 &&? V "box" + 0 + 1 <=? V "box$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 0 ;;
       "$a" ::= V "box" + 1 ;;
       ASSERT (V "box$b" <=? V "box" + 1 &&? V "box" + 1 + 1 <=? V "box$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 0 ;;
       "$a" ::= V "box" + 2 ;;
       ASSERT (V "box$b" <=? V "box" + 2 &&? V "box" + 2 + 1 <=? V "box$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= V "w" ;;
       "$a" ::= V "box" + 8 ;;
       ASSERT (V "box$b" <=? V "box" + 8 &&? V "box" + 8 + 4 <=? V "box$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$v" ::= BV.add 32 (V "w") 1 ;;
       "$a" ::= V "box" + 12 ;;
       ASSERT (V "box$b" <=? V "box" + 12 &&? V "box" + 12 + 4 <=? V "box$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$v" ::= BV.add 32 (V "o") 1 ;;
       "$a" ::= V "p_stop" + 0 ;;
       ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      G "ret_nest_sign" ::= 1 ;;
      RET)) ;;
  "lim" ::= BV.add 32 (V "o") 9 ;;
  WHEN (V "tsz" <? V "lim") ("lim" ::= V "tsz") ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "box" + 4 ;;
   ASSERT (V "box$b" <=? V "box" + 4 &&? V "box" + 4 + 4 <=? V "box$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? V "lim") (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" >=? 48 &&? V "a" <=? 57) (
        ("$a" ::= V "box" + 4 ;;
         ASSERT (V "box$b" <=? V "box" + 4 &&? V "box" + 4 + 4 <=? V "box$e") ;;
         "num" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("$a" ::= V "txt" + V "o" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= BV.sub 32 (BV.add 32 (BV.mul 32 (V "num") 10) (V "a")) 48 ;;
         "$a" ::= V "box" + 4 ;;
         ASSERT (V "box$b" <=? V "box" + 4 &&? V "box" + 4 + 4 <=? V "box$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        "o" ::= BV.add 32 (V "o") 1) (
        "go" ::= 0)) (
      "go" ::= 0)) ;;
  WHEN (V "first" <? V "o" &&? V "o" <? V "tsz") (
    ("$a" ::= V "txt" + V "o" ;;
     ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "a" ==? 46) (
      "hit" ::= 1) (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" ==? 41) ("hit" ::= 1) ("hit" ::= 0)) ;;
    WHEN (V "hit" ==? 1) (
      IF (V "tsz" <=? BV.add 32 (V "o") 1) (
        "ok" ::= 1) (
        ("$a" ::= V "txt" + BV.add 32 (V "o") 1 ;;
         ASSERT (V "txt$b" <=? V "txt" + BV.add 32 (V "o") 1 &&? V "txt" + BV.add 32 (V "o") 1 + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "a" ==? 32 ||? V "a" ==? 9) (
          "ok" ::= 1) (
          ("$a" ::= V "txt" + BV.add 32 (V "o") 1 ;;
           ASSERT (V "txt$b" <=? V "txt" + BV.add 32 (V "o") 1 &&? V "txt" + BV.add 32 (V "o") 1 + 1 <=? V "txt$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "a" ==? 13 ||? V "a" ==? 10) ("ok" ::= 1) ("ok" ::= 0))) ;;
      WHEN (V "ok" ==? 1) (
        ("$a" ::= V "txt" + V "o" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= V "a" ;;
         "$a" ::= V "box" + 0 ;;
         ASSERT (V "box$b" <=? V "box" + 0 &&? V "box" + 0 + 1 <=? V "box$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 0 ;;
         "$a" ::= V "box" + 1 ;;
         ASSERT (V "box$b" <=? V "box" + 1 &&? V "box" + 1 + 1 <=? V "box$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 0 ;;
         "$a" ::= V "box" + 2 ;;
         ASSERT (V "box$b" <=? V "box" + 2 &&? V "box" + 2 + 1 <=? V "box$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= V "w" ;;
         "$a" ::= V "box" + 8 ;;
         ASSERT (V "box$b" <=? V "box" + 8 &&? V "box" + 8 + 4 <=? V "box$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        ("$v" ::= BV.add 32 (BV.sub 32 (BV.add 32 (V "w") (V "o")) (V "first")) 1 ;;
         "$a" ::= V "box" + 12 ;;
         ASSERT (V "box$b" <=? V "box" + 12 &&? V "box" + 12 + 4 <=? V "box$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        ("$v" ::= BV.add 32 (V "o") 1 ;;
         "$a" ::= V "p_stop" + 0 ;;
         ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        G "ret_nest_sign" ::= 1 ;;
        RET))) ;;
  G "ret_nest_sign" ::= 0 ;;
  RET

def find_charBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  (G "ret_find_char" ::= 0 ;;
   G "ret_find_char$b" ::= 0 ;;
   G "ret_find_char$e" ::= 0) ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? BV.cast 8 (V "c")) (
      (G "ret_find_char" ::= V "s" + V "i" ;;
       G "ret_find_char$b" ::= V "s$b" ;;
       G "ret_find_char$e" ::= V "s$e") ;;
      "go" ::= 0) (
      IF (V "x" ==? 0) ("go" ::= 0) ("i" ::= V "i" + 1)))

def row_endBody : Cmd :=
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? G "$n") (
      ("$a" ::= G "$in" + V "o" ;;
       ASSERT (G "$in$b" <=? G "$in" + V "o" &&? G "$in" + V "o" + 1 <=? G "$in$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 10) ("go" ::= 0) ("o" ::= V "o" + 1)) (
      "go" ::= 0)) ;;
  G "ret_row_end" ::= V "o" ;;
  RET

/-- Line openings: `lead_width` skips the blanks at a position, counting a tab
as a move to the next multiple of 4, and returns the width added; `nest_sign`
recognises at a position, when the width so far is below the state's
threshold (4 here), a `>`, a bullet (`-`, `+` or `*`) or a number of at most
nine digits followed by `.` or `)`, the bullet or number followed by a blank,
a line break or the end of the text. It fills the 24-byte record `box`: the
sign character at 0, two flag bytes at 1 and 2, the number at 4 (32-bit,
only for a numbered sign), the width before the sign at 8 and the width up
to its content at 12. The harness, at every line start, skips the blanks,
then takes signs and the blanks after them while there are any, adding each
sign's width. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_hash" : GVar), ("h_count" : GVar), ("h_off" : GVar), ("h_e" : GVar), ("h_c" : GVar), ("h_r" : GVar), ("ret_row_end" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("h_cx" : GVar), ("h_cx$b" : GVar), ("h_cx$e" : GVar), ("ret_lead_width" : GVar), ("ret_nest_sign" : GVar), ("h_tot" : GVar), ("h_w" : GVar), ("h_go" : GVar), ("h_d" : GVar), ("g_bullets" : GVar), ("g_bullets$b" : GVar), ("g_bullets$e" : GVar), ("h_box" : GVar), ("h_box$b" : GVar), ("h_box$e" : GVar), ("h_o" : GVar), ("h_o$b" : GVar), ("h_o$e" : GVar), ("h_o2" : GVar), ("h_o2$b" : GVar), ("h_o2$e" : GVar)]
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
    (("main", proc [] ["$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("lead_width", proc ["cx", "cx$b", "cx$e", "base_w", "first", "p_stop", "p_stop$b", "p_stop$e"] ["txt", "txt$b", "txt$e", "tsz", "o", "w", "a", "go", "$a", "$v"] lead_widthBody) : PName × Proc),
    (("nest_sign", proc ["cx", "cx$b", "cx$e", "w", "first", "p_stop", "p_stop$b", "p_stop$e", "box", "box$b", "box$e"] ["txt", "txt$b", "txt$e", "tsz", "o", "a", "lim", "thr", "ok", "hit", "num", "go", "$a", "$v"] nest_signBody) : PName × Proc),
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["i", "x", "go", "$a", "$v"] find_charBody) : PName × Proc),
    (("row_end", proc ["o"] ["c", "go", "$a", "$v"] row_endBody) : PName × Proc)]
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
  σ.gv "$n" < 2 ^ 32

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T432
