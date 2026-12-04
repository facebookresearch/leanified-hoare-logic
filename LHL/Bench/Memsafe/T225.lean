/-
  memsafe benchmark `memsafe_225`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T225Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T225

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
   (CALL "galloc" [302] ;;
    G "g_obj" ::= G "ret_galloc" + 0 ;;
    G "g_obj$b" ::= G "ret_galloc$b" ;;
    G "g_obj$e" ::= G "ret_galloc$e") ;;
   G "h_m" ::= G "$n" ;;
   CALL "alloca" [8] ;;
   (G "h_cnt" ::= G "ret_alloca" + 0 ;;
    G "h_cnt$b" ::= G "ret_alloca$b" ;;
    G "h_cnt$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "h_cnt" + 0 ;;
    ASSERT (G "h_cnt$b" <=? G "h_cnt" + 0 &&? G "h_cnt" + 0 + 8 <=? G "h_cnt$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "h_sunk" ::= 0 ;;
   G "h_total" ::= 0 ;;
   G "h_h" ::= 2166136261 ;;
   G "h_sres" ::= 0 ;;
   G "h_pres" ::= 0 ;;
   G "h_fres" ::= 0 ;;
   G "h_stop" ::= 0 ;;
   CALL "malloc" [32] ;;
   (G "h_out" ::= G "ret_malloc" + 0 ;;
    G "h_out$b" ::= G "ret_malloc$b" ;;
    G "h_out$e" ::= G "ret_malloc$e") ;;
   CALL "unpack_reset" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e"] ;;
   WHILE (G "h_sunk" <? G "h_m" &&? G "h_stop" ==? 0) (
     CALL "unpack_feed" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e", G "$in" + G "h_sunk", G "$in$b", G "$in$e", BV.sub 64 (G "h_m") (G "h_sunk"), G "h_cnt" + 0, G "h_cnt$b", G "h_cnt$e"] ;;
     G "h_sres" ::= G "ret_unpack_feed" ;;
     IF (G "h_sres" <? 0) (
       G "h_stop" ::= 1) (
       ("$a" ::= G "h_cnt" + 0 ;;
        ASSERT (G "h_cnt$b" <=? G "h_cnt" + 0 &&? G "h_cnt" + 0 + 8 <=? G "h_cnt$e") ;;
        G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       G "h_sunk" ::= BV.add 64 (G "h_sunk") (G "h_c") ;;
       G "h_more" ::= 1 ;;
       WHILE (G "h_more" ==? 1) (
         CALL "unpack_drain" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e", G "h_out" + 0, G "h_out$b", G "h_out$e", 32, G "h_cnt" + 0, G "h_cnt$b", G "h_cnt$e"] ;;
         G "h_pres" ::= G "ret_unpack_drain" ;;
         IF (G "h_pres" <? 0) (
           G "h_stop" ::= 1) (
           ("$a" ::= G "h_cnt" + 0 ;;
            ASSERT (G "h_cnt$b" <=? G "h_cnt" + 0 &&? G "h_cnt" + 0 + 8 <=? G "h_cnt$e") ;;
            G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           CALL "mix" [G "h_h", G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_c"] ;;
           G "h_h" ::= G "ret_mix" ;;
           G "h_total" ::= BV.add 64 (G "h_total") (G "h_c")) ;;
         IF (G "h_pres" ==? 1) (G "h_more" ::= 1) (G "h_more" ::= 0)))) ;;
   CALL "unpack_end" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e"] ;;
   G "h_fres" ::= G "ret_unpack_end") ;;
  G "stk_top" ::= V "$sp"

def mixBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "p" + V "i" ;;
     ASSERT (V "p$b" <=? V "p" + V "i" &&? V "p" + V "i" + 1 <=? V "p$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    "h" ::= BV.mul 32 (BV.xor 32 (V "h") (V "b")) 16777619 ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  G "ret_mix" ::= V "h" ;;
  RET

def unpack_resetBody : Cmd :=
  "rs" ::= BV.shl 64 1 8 ;;
  "is" ::= 32 ;;
  ("$a" ::= V "obj" + 13 ;;
   "$v" ::= 288 ;;
   ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  CALL "memset" [V "q" + 0, V "q$b", V "q$e", 0, BV.add 64 (V "rs") (V "is")] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 10 ;;
   ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 2 ;;
   ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 12 ;;
   ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 11 ;;
   ASSERT (V "obj$b" <=? V "obj" + 11 &&? V "obj" + 11 + 1 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 4 ;;
   ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 6 ;;
   ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "obj" + 8 ;;
  ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  SKIP

def unpack_feedBody : Cmd :=
  WHEN (V "obj" ==? 0 ||? V "src" ==? 0 ||? V "got" ==? 0) (
    G "ret_unpack_feed" ::= -1 ;;
    RET) ;;
  ("$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "rem" ::= BV.sub 64 32 (V "x") ;;
  WHEN (V "rem" ==? 0) (
    ("$v" ::= 0 ;;
     "$a" ::= V "got" + 0 ;;
     ASSERT (V "got$b" <=? V "got" + 0 &&? V "got" + 0 + 8 <=? V "got$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    G "ret_unpack_feed" ::= 1 ;;
    RET) ;;
  WHEN (V "rem" <? V "sz") ("sz" ::= V "rem") ;;
  ("$a" ::= V "obj" + 13 ;;
   "$v" ::= 288 ;;
   ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("q" ::= V "q" + V "x" ;;
   "q$b" ::= V "q$b" ;;
   "q$e" ::= V "q$e") ;;
  CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "src" + 0, V "src$b", V "src$e", V "sz"] ;;
  ("$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= BV.add 64 (V "x") (V "sz") ;;
   "$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= V "sz" ;;
   "$a" ::= V "got" + 0 ;;
   ASSERT (V "got$b" <=? V "got" + 0 &&? V "got" + 0 + 8 <=? V "got$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_unpack_feed" ::= 0 ;;
  RET

def take_bitsBody : Cmd :=
  "acc" ::= 0 ;;
  "i" ::= 0 ;;
  WHEN (V "k" >? 15) (
    G "ret_take_bits" ::= 65535 ;;
    RET) ;;
  ("$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (V "x" ==? 0) (
    ("$a" ::= V "obj" + 12 ;;
     ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "b" <? BV.shl 32 1 (V "k" - 1)) (
      G "ret_take_bits" ::= 65535 ;;
      RET)) ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "obj" + 12 ;;
     ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "b" ==? 0) (
      ("$a" ::= V "obj" + 0 ;;
       ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "x" ==? 0) (
        G "ret_take_bits" ::= 65535 ;;
        RET) ;;
      ("$a" ::= V "obj" + 2 ;;
       ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= BV.add 16 (V "y") 1 ;;
       "$a" ::= V "obj" + 2 ;;
       ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("$a" ::= V "obj" + 13 ;;
       "$v" ::= 288 ;;
       ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$a" ::= V "q" + V "y" ;;
       ASSERT (V "q$b" <=? V "q" + V "y" &&? V "q" + V "y" + 1 <=? V "q$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "x" ;;
       "$a" ::= V "obj" + 11 ;;
       ASSERT (V "obj$b" <=? V "obj" + 11 &&? V "obj" + 11 + 1 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= V "obj" + 2 ;;
       ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "obj" + 0 ;;
       ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "x" ==? V "y") (
        ("$v" ::= 0 ;;
         "$a" ::= V "obj" + 2 ;;
         ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        "$v" ::= 0 ;;
        "$a" ::= V "obj" + 0 ;;
        ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        SKIP) ;;
      "$v" ::= 128 ;;
      "$a" ::= V "obj" + 12 ;;
      ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "acc" ::= BV.shl 16 (V "acc") 1 ;;
    ("$a" ::= V "obj" + 11 ;;
     ASSERT (V "obj$b" <=? V "obj" + 11 &&? V "obj" + 11 + 1 <=? V "obj$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "obj" + 12 ;;
     ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 32 (V "x") (V "b") !=? 0) ("acc" ::= BV.bor 16 (V "acc") 1) ;;
    ("$a" ::= V "obj" + 12 ;;
     ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= BV.lshr 32 (V "b") 1 ;;
     "$a" ::= V "obj" + 12 ;;
     ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "i" ::= V "i" + 1) ;;
  G "ret_take_bits" ::= V "acc" ;;
  RET

def emit_byteBody : Cmd :=
  ("$a" ::= V "d" + 0 ;;
   ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
   "w" ::= A "mem" (V "$a") ;;
   "w$b" ::= A "mbase" (V "$a") ;;
   "w$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "d" + 16 ;;
   ASSERT (V "d$b" <=? V "d" + 16 &&? V "d" + 16 + 8 <=? V "d$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "x") 1 ;;
   "$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  "$v" ::= V "b" ;;
  "$a" ::= V "w" + V "x" ;;
  ASSERT (V "w$b" <=? V "w" + V "x" &&? V "w" + V "x" + 1 <=? V "w$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def u_flagBody : Cmd :=
  CALL "take_bits" [V "obj" + 0, V "obj$b", V "obj$e", 1] ;;
  "x" ::= G "ret_take_bits" ;;
  IF (V "x" ==? 65535) (
    G "ret_u_flag" ::= 0 ;;
    RET) (
    IF (V "x" !=? 0) (
      G "ret_u_flag" ::= 1 ;;
      RET) (
      IF (8 <? 8) (
        G "ret_u_flag" ::= 2 ;;
        RET) (
        ("$v" ::= 0 ;;
         "$a" ::= V "obj" + 6 ;;
         ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         SKIP) ;;
        G "ret_u_flag" ::= 3 ;;
        RET)))

def u_litBody : Cmd :=
  ("$a" ::= V "d" + 16 ;;
   ASSERT (V "d$b" <=? V "d" + 16 &&? V "d" + 16 + 8 <=? V "d$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "d" + 8 ;;
   ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 8 <=? V "d$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  IF (V "x" <? V "y") (
    CALL "take_bits" [V "obj" + 0, V "obj$b", V "obj$e", 8] ;;
    "v" ::= G "ret_take_bits" ;;
    WHEN (V "v" ==? 65535) (
      G "ret_u_lit" ::= 1 ;;
      RET) ;;
    ("$a" ::= V "obj" + 13 ;;
     "$v" ::= 288 ;;
     ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
     "w" ::= V "$a" ;;
     "w$b" ::= V "$a" ;;
     "w$e" ::= V "$a" + V "$v") ;;
    ("w" ::= V "w" + 32 ;;
     "w$b" ::= V "w$b" ;;
     "w$e" ::= V "w$e") ;;
    "m" ::= 255 ;;
    "c" ::= BV.band 32 (V "v") 255 ;;
    ("$a" ::= V "obj" + 8 ;;
     ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
     "h" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= BV.add 16 (V "h") 1 ;;
     "$a" ::= V "obj" + 8 ;;
     ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= V "c" ;;
     "$a" ::= V "w" + BV.band 32 (V "h") (V "m") ;;
     ASSERT (V "w$b" <=? V "w" + BV.band 32 (V "h") (V "m") &&? V "w" + BV.band 32 (V "h") (V "m") + 1 <=? V "w$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    CALL "emit_byte" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e", V "c"] ;;
    G "ret_u_lit" ::= 0 ;;
    RET) (
    G "ret_u_lit" ::= 1 ;;
    RET)

def u_dist_hiBody : Cmd :=
  "n" ::= 8 ;;
  CALL "take_bits" [V "obj" + 0, V "obj$b", V "obj$e", BV.cast 8 (V "n" - 8)] ;;
  "x" ::= G "ret_take_bits" ;;
  WHEN (V "x" ==? 65535) (
    G "ret_u_dist_hi" ::= 2 ;;
    RET) ;;
  ("$v" ::= BV.shl 32 (V "x") 8 ;;
   "$a" ::= V "obj" + 6 ;;
   ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  G "ret_u_dist_hi" ::= 3 ;;
  RET

def u_dist_loBody : Cmd :=
  "n" ::= 8 ;;
  IF (V "n" <? 8) ("k" ::= V "n") ("k" ::= 8) ;;
  CALL "take_bits" [V "obj" + 0, V "obj$b", V "obj$e", V "k"] ;;
  "x" ::= G "ret_take_bits" ;;
  WHEN (V "x" ==? 65535) (
    G "ret_u_dist_lo" ::= 3 ;;
    RET) ;;
  ("$a" ::= V "obj" + 6 ;;
   ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= BV.bor 32 (V "y") (V "x") ;;
   "$a" ::= V "obj" + 6 ;;
   ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "obj" + 6 ;;
   ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= BV.add 16 (V "y") 1 ;;
   "$a" ::= V "obj" + 6 ;;
   ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  "n" ::= 4 ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 4 ;;
   ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  IF (V "n" >? 8) (
    G "ret_u_dist_lo" ::= 4 ;;
    RET) (
    G "ret_u_dist_lo" ::= 5 ;;
    RET)

def u_len_hiBody : Cmd :=
  "n" ::= 4 ;;
  CALL "take_bits" [V "obj" + 0, V "obj$b", V "obj$e", BV.cast 8 (V "n" - 8)] ;;
  "x" ::= G "ret_take_bits" ;;
  WHEN (V "x" ==? 65535) (
    G "ret_u_len_hi" ::= 4 ;;
    RET) ;;
  ("$v" ::= BV.shl 32 (V "x") 8 ;;
   "$a" ::= V "obj" + 4 ;;
   ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  G "ret_u_len_hi" ::= 5 ;;
  RET

def u_len_loBody : Cmd :=
  "n" ::= 4 ;;
  IF (V "n" <? 8) ("k" ::= V "n") ("k" ::= 8) ;;
  CALL "take_bits" [V "obj" + 0, V "obj$b", V "obj$e", V "k"] ;;
  "x" ::= G "ret_take_bits" ;;
  WHEN (V "x" ==? 65535) (
    G "ret_u_len_lo" ::= 5 ;;
    RET) ;;
  ("$a" ::= V "obj" + 4 ;;
   ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= BV.bor 32 (V "y") (V "x") ;;
   "$a" ::= V "obj" + 4 ;;
   ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "obj" + 4 ;;
   ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= BV.add 16 (V "y") 1 ;;
   "$a" ::= V "obj" + 4 ;;
   ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  G "ret_u_len_lo" ::= 6 ;;
  RET

def u_copyBody : Cmd :=
  ("$a" ::= V "d" + 8 ;;
   ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 8 <=? V "d$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "d" + 16 ;;
   ASSERT (V "d$b" <=? V "d" + 16 &&? V "d" + 16 + 8 <=? V "d$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "cnt" ::= BV.sub 64 (V "y") (V "x") ;;
  WHEN (V "cnt" >? 0) (
    "i" ::= 0 ;;
    ("$a" ::= V "obj" + 4 ;;
     ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "x" <? V "cnt") (
      "$a" ::= V "obj" + 4 ;;
      ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
      "cnt" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$a" ::= V "obj" + 13 ;;
     "$v" ::= 288 ;;
     ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
     "w" ::= V "$a" ;;
     "w$b" ::= V "$a" ;;
     "w$e" ::= V "$a" + V "$v") ;;
    ("w" ::= V "w" + 32 ;;
     "w$b" ::= V "w$b" ;;
     "w$e" ::= V "w$e") ;;
    "m" ::= 255 ;;
    ("$a" ::= V "obj" + 6 ;;
     ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
     "dd" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHILE (V "i" <? V "cnt") (
      ("$a" ::= V "obj" + 8 ;;
       ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
       "h" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "w" + BV.band 32 (BV.sub 32 (V "h") (V "dd")) (V "m") ;;
       ASSERT (V "w$b" <=? V "w" + BV.band 32 (BV.sub 32 (V "h") (V "dd")) (V "m") &&? V "w" + BV.band 32 (BV.sub 32 (V "h") (V "dd")) (V "m") + 1 <=? V "w$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      CALL "emit_byte" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e", V "c"] ;;
      ("$a" ::= V "obj" + 8 ;;
       ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
       "h" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= V "c" ;;
       "$a" ::= V "w" + BV.band 32 (V "h") (V "m") ;;
       ASSERT (V "w$b" <=? V "w" + BV.band 32 (V "h") (V "m") &&? V "w" + BV.band 32 (V "h") (V "m") + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= V "obj" + 8 ;;
       ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
       "h" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= BV.add 16 (V "h") 1 ;;
       "$a" ::= V "obj" + 8 ;;
       ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      "i" ::= BV.add 64 (V "i") 1) ;;
    ("$a" ::= V "obj" + 4 ;;
     ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$v" ::= BV.sub 64 (V "x") (V "cnt") ;;
     "$a" ::= V "obj" + 4 ;;
     ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$a" ::= V "obj" + 4 ;;
     ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "x" ==? 0) (
      G "ret_u_copy" ::= 0 ;;
      RET)) ;;
  G "ret_u_copy" ::= 6 ;;
  RET

def unpack_drainBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (WHEN (V "obj" ==? 0 ||? V "ob" ==? 0 ||? V "olen" ==? 0) (
     G "ret_unpack_drain" ::= -1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "olen" + 0 ;;
    ASSERT (V "olen$b" <=? V "olen" + 0 &&? V "olen" + 0 + 8 <=? V "olen$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "alloca" [24] ;;
   ("d" ::= G "ret_alloca" + 0 ;;
    "d$b" ::= G "ret_alloca$b" ;;
    "d$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "ob" ;;
    "$a" ::= V "d" + 0 ;;
    ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "ob$b" ;;
    "mend"⟦V "$a"⟧ ::= V "ob$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$v" ::= V "cap" ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 8 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= V "olen" ;;
    "$a" ::= V "d" + 16 ;;
    ASSERT (V "d$b" <=? V "d" + 16 &&? V "d" + 16 + 8 <=? V "d$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "olen$b" ;;
    "mend"⟦V "$a"⟧ ::= V "olen$e" ;;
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
     ("$a" ::= V "obj" + 10 ;;
      ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
      "s0" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "s0" ==? 0) (
       CALL "u_flag" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
       "$v" ::= G "ret_u_flag" ;;
       "$a" ::= V "obj" + 10 ;;
       ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) (
       IF (V "s0" ==? 1) (
         CALL "u_lit" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
         "$v" ::= G "ret_u_lit" ;;
         "$a" ::= V "obj" + 10 ;;
         ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) (
         IF (V "s0" ==? 2) (
           CALL "u_dist_hi" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
           "$v" ::= G "ret_u_dist_hi" ;;
           "$a" ::= V "obj" + 10 ;;
           ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) (
           IF (V "s0" ==? 3) (
             CALL "u_dist_lo" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
             "$v" ::= G "ret_u_dist_lo" ;;
             "$a" ::= V "obj" + 10 ;;
             ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) (
             IF (V "s0" ==? 4) (
               CALL "u_len_hi" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
               "$v" ::= G "ret_u_len_hi" ;;
               "$a" ::= V "obj" + 10 ;;
               ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) (
               IF (V "s0" ==? 5) (
                 CALL "u_len_lo" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
                 "$v" ::= G "ret_u_len_lo" ;;
                 "$a" ::= V "obj" + 10 ;;
                 ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) (
                 IF (V "s0" ==? 6) (
                   CALL "u_copy" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
                   "$v" ::= G "ret_u_copy" ;;
                   "$a" ::= V "obj" + 10 ;;
                   ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) (
                   G "ret_unpack_drain" ::= -2 ;;
                   G "stk_top" ::= V "$sp" ;;
                   RET))))))) ;;
     ("$a" ::= V "obj" + 10 ;;
      ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
      "s" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "s" ==? V "s0") (
       ("$a" ::= V "olen" + 0 ;;
        ASSERT (V "olen$b" <=? V "olen" + 0 &&? V "olen" + 0 + 8 <=? V "olen$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       WHEN (V "x" ==? V "cap") (
         G "ret_unpack_drain" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       G "ret_unpack_drain" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET))) ;;
  G "stk_top" ::= V "$sp"

def unpack_endBody : Cmd :=
  WHEN (V "obj" ==? 0) (
    G "ret_unpack_end" ::= -1 ;;
    RET) ;;
  ("$a" ::= V "obj" + 10 ;;
   ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "s" ==? 0) (
    ("$a" ::= V "obj" + 0 ;;
     ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (V "x" ==? 0) (
      G "ret_unpack_end" ::= 0 ;;
      RET) (
      G "ret_unpack_end" ::= 1 ;;
      RET)) (
    IF (V "s" ==? 3 ||? V "s" ==? 2 ||? V "s" ==? 5 ||? V "s" ==? 4) (
      ("$a" ::= V "obj" + 0 ;;
       ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (V "x" ==? 0) (
        G "ret_unpack_end" ::= 0 ;;
        RET) (
        G "ret_unpack_end" ::= 1 ;;
        RET)) (
      IF (V "s" ==? 1) (
        ("$a" ::= V "obj" + 0 ;;
         ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        IF (V "x" ==? 0) (
          G "ret_unpack_end" ::= 0 ;;
          RET) (
          G "ret_unpack_end" ::= 1 ;;
          RET)) (
        G "ret_unpack_end" ::= 1 ;;
        RET)))

/-- The unpacker of the library code over the whole input: feed what fits, then drain into a constant `CHUNK_OUT`-byte buffer until a
drain stops returning 1; repeat until all is fed, then the end call. The
output is folded into a 32-bit hash (`mix`). A negative result stops the
loop (`h_stop`). The count is one 8-byte stack cell; the C's
`do { ... } while (r == 1)` runs while `h_more` is 1. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_unpack_feed" : GVar), ("ret_take_bits" : GVar), ("ret_u_flag" : GVar), ("ret_u_lit" : GVar), ("ret_u_dist_hi" : GVar), ("ret_u_dist_lo" : GVar), ("ret_u_len_hi" : GVar), ("ret_u_len_lo" : GVar), ("ret_u_copy" : GVar), ("ret_unpack_drain" : GVar), ("ret_unpack_end" : GVar), ("ret_mix" : GVar), ("h_m" : GVar), ("h_sunk" : GVar), ("h_total" : GVar), ("h_h" : GVar), ("h_sres" : GVar), ("h_pres" : GVar), ("h_fres" : GVar), ("h_stop" : GVar), ("h_c" : GVar), ("h_more" : GVar), ("g_obj" : GVar), ("g_obj$b" : GVar), ("g_obj$e" : GVar), ("h_cnt" : GVar), ("h_cnt$b" : GVar), ("h_cnt$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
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
    (("mix", proc ["h", "p", "p$b", "p$e", "k"] ["i", "b", "$a", "$v"] mixBody) : PName × Proc),
    (("unpack_reset", proc ["obj", "obj$b", "obj$e"] ["rs", "is", "q", "q$b", "q$e", "$a", "$v"] unpack_resetBody) : PName × Proc),
    (("unpack_feed", proc ["obj", "obj$b", "obj$e", "src", "src$b", "src$e", "sz", "got", "got$b", "got$e"] ["x", "rem", "q", "q$b", "q$e", "$a", "$v"] unpack_feedBody) : PName × Proc),
    (("take_bits", proc ["obj", "obj$b", "obj$e", "k"] ["acc", "i", "x", "y", "b", "q", "q$b", "q$e", "$a", "$v"] take_bitsBody) : PName × Proc),
    (("emit_byte", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e", "b"] ["x", "w", "w$b", "w$e", "p", "p$b", "p$e", "$a", "$v"] emit_byteBody) : PName × Proc),
    (("u_flag", proc ["obj", "obj$b", "obj$e"] ["x", "$a", "$v"] u_flagBody) : PName × Proc),
    (("u_lit", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e"] ["x", "y", "v", "m", "c", "h", "p", "p$b", "p$e", "w", "w$b", "w$e", "$a", "$v"] u_litBody) : PName × Proc),
    (("u_dist_hi", proc ["obj", "obj$b", "obj$e"] ["n", "x", "$a", "$v"] u_dist_hiBody) : PName × Proc),
    (("u_dist_lo", proc ["obj", "obj$b", "obj$e"] ["n", "k", "x", "y", "$a", "$v"] u_dist_loBody) : PName × Proc),
    (("u_len_hi", proc ["obj", "obj$b", "obj$e"] ["n", "x", "$a", "$v"] u_len_hiBody) : PName × Proc),
    (("u_len_lo", proc ["obj", "obj$b", "obj$e"] ["n", "k", "x", "y", "$a", "$v"] u_len_loBody) : PName × Proc),
    (("u_copy", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e"] ["x", "y", "cnt", "i", "m", "dd", "h", "c", "p", "p$b", "p$e", "w", "w$b", "w$e", "$a", "$v"] u_copyBody) : PName × Proc),
    (("unpack_drain", proc ["obj", "obj$b", "obj$e", "ob", "ob$b", "ob$e", "cap", "olen", "olen$b", "olen$e"] ["s0", "s", "x", "go", "d", "d$b", "d$e", "$a", "$v", "$sp"] unpack_drainBody) : PName × Proc),
    (("unpack_end", proc ["obj", "obj$b", "obj$e"] ["s", "x", "$a", "$v"] unpack_endBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `8192` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 8192 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T225
