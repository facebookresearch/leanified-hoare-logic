/-
  memsafe benchmark `memsafe_400`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T400Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T400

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
   (CALL "galloc" [1554] ;;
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
   CALL "pack_reset" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e"] ;;
   WHILE (G "h_sunk" <? G "h_m" &&? G "h_stop" ==? 0) (
     CALL "pack_feed" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e", G "$in" + G "h_sunk", G "$in$b", G "$in$e", BV.sub 64 (G "h_m") (G "h_sunk"), G "h_cnt" + 0, G "h_cnt$b", G "h_cnt$e"] ;;
     G "h_sres" ::= G "ret_pack_feed" ;;
     IF (G "h_sres" <? 0) (
       G "h_stop" ::= 1) (
       ("$a" ::= G "h_cnt" + 0 ;;
        ASSERT (G "h_cnt$b" <=? G "h_cnt" + 0 &&? G "h_cnt" + 0 + 8 <=? G "h_cnt$e") ;;
        G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       G "h_sunk" ::= BV.add 64 (G "h_sunk") (G "h_c") ;;
       WHEN (G "h_sunk" ==? G "h_m") (
         CALL "pack_end" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e"]) ;;
       G "h_more" ::= 1 ;;
       WHILE (G "h_more" ==? 1) (
         CALL "pack_drain" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e", G "h_out" + 0, G "h_out$b", G "h_out$e", 32, G "h_cnt" + 0, G "h_cnt$b", G "h_cnt$e"] ;;
         G "h_pres" ::= G "ret_pack_drain" ;;
         IF (G "h_pres" <? 0) (
           G "h_stop" ::= 1) (
           ("$a" ::= G "h_cnt" + 0 ;;
            ASSERT (G "h_cnt$b" <=? G "h_cnt" + 0 &&? G "h_cnt" + 0 + 8 <=? G "h_cnt$e") ;;
            G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
           CALL "mix" [G "h_h", G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_c"] ;;
           G "h_h" ::= G "ret_mix" ;;
           G "h_total" ::= BV.add 64 (G "h_total") (G "h_c")) ;;
         IF (G "h_pres" ==? 1) (G "h_more" ::= 1) (G "h_more" ::= 0)))) ;;
   CALL "pack_end" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e"] ;;
   G "h_fres" ::= G "ret_pack_end" ;;
   WHEN (G "h_fres" ==? 1) (
     (G "h_more" ::= 1 ;;
      WHILE (G "h_more" ==? 1) (
        CALL "pack_drain" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e", G "h_out" + 0, G "h_out$b", G "h_out$e", 32, G "h_cnt" + 0, G "h_cnt$b", G "h_cnt$e"] ;;
        G "h_pres" ::= G "ret_pack_drain" ;;
        WHEN (G "h_pres" >=? 0) (
          ("$a" ::= G "h_cnt" + 0 ;;
           ASSERT (G "h_cnt$b" <=? G "h_cnt" + 0 &&? G "h_cnt" + 0 + 8 <=? G "h_cnt$e") ;;
           G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          CALL "mix" [G "h_h", G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_c"] ;;
          G "h_h" ::= G "ret_mix" ;;
          G "h_total" ::= BV.add 64 (G "h_total") (G "h_c")) ;;
        IF (G "h_pres" ==? 1) (G "h_more" ::= 1) (G "h_more" ::= 0))) ;;
     CALL "pack_end" [G "g_obj" + 0, G "g_obj$b", G "g_obj$e"] ;;
     G "h_fres" ::= G "ret_pack_end")) ;;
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

def in_capBody : Cmd :=
  G "ret_in_cap" ::= BV.cast 16 (BV.shl 32 1 8) ;;
  RET

def in_offBody : Cmd :=
  CALL "in_cap" [] ;;
  G "ret_in_off" ::= G "ret_in_cap" ;;
  RET

def ahead_capBody : Cmd :=
  G "ret_ahead_cap" ::= BV.cast 16 (BV.shl 32 1 4) ;;
  RET

def endingBody : Cmd :=
  ("$a" ::= V "obj" + 11 ;;
   ASSERT (V "obj$b" <=? V "obj" + 11 &&? V "obj" + 11 + 1 <=? V "obj$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_ending" ::= BV.band 32 (V "f") 1 ;;
  RET

def has_roomBody : Cmd :=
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
    G "ret_has_room" ::= 1 ;;
    RET) (
    G "ret_has_room" ::= 0 ;;
    RET)

def pack_resetBody : Cmd :=
  "ws" ::= BV.shl 64 2 8 ;;
  ("$a" ::= V "obj" + 1042 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  CALL "memset" [V "q" + 0, V "q$b", V "q$e", 0, V "ws"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 12 ;;
   ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 2 ;;
   ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 11 ;;
   ASSERT (V "obj$b" <=? V "obj" + 11 &&? V "obj" + 11 + 1 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 128 ;;
   "$a" ::= V "obj" + 14 ;;
   ASSERT (V "obj$b" <=? V "obj" + 14 &&? V "obj" + 14 + 1 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 13 ;;
   ASSERT (V "obj$b" <=? V "obj" + 13 &&? V "obj" + 13 + 1 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 4 ;;
   ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 8 ;;
   ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "obj" + 10 ;;
  ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def pack_feedBody : Cmd :=
  WHEN (V "obj" ==? 0 ||? V "src" ==? 0 ||? V "got" ==? 0) (
    G "ret_pack_feed" ::= -1 ;;
    RET) ;;
  CALL "ending" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
  WHEN (G "ret_ending" !=? 0) (
    G "ret_pack_feed" ::= -2 ;;
    RET) ;;
  ("$a" ::= V "obj" + 12 ;;
   ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "s" !=? 0) (
    G "ret_pack_feed" ::= -2 ;;
    RET) ;;
  CALL "in_off" [] ;;
  ("$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "wo" ::= BV.cast 16 (G "ret_in_off" + V "x") ;;
  CALL "in_cap" [] ;;
  "c" ::= G "ret_in_cap" ;;
  ("$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "rem" ::= BV.sub 16 (V "c") (V "x") ;;
  IF (V "rem" <? V "sz") ("cp" ::= BV.cast 16 (V "rem")) ("cp" ::= BV.cast 16 (V "sz")) ;;
  ("$a" ::= V "obj" + 1042 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("q" ::= V "q" + V "wo" ;;
   "q$b" ::= V "q$b" ;;
   "q$e" ::= V "q$e") ;;
  CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "src" + 0, V "src$b", V "src$e", V "cp"] ;;
  ("$v" ::= V "cp" ;;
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
  ("$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  ("$v" ::= BV.add 32 (V "x") (V "cp") ;;
   "$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  WHEN (V "cp" ==? V "rem") (
    "$v" ::= 1 ;;
    "$a" ::= V "obj" + 12 ;;
    ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  G "ret_pack_feed" ::= 0 ;;
  RET

def put_bitsBody : Cmd :=
  "t" ::= 0 ;;
  WHEN (V "k" ==? 8) (
    ("$a" ::= V "obj" + 14 ;;
     ASSERT (V "obj$b" <=? V "obj" + 14 &&? V "obj" + 14 + 1 <=? V "obj$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "x" ==? 128) ("t" ::= 1)) ;;
  IF (V "t" ==? 1) (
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
     "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= BV.add 64 (V "y") 1 ;;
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
    "$a" ::= V "w" + V "y" ;;
    ASSERT (V "w$b" <=? V "w" + V "y" &&? V "w" + V "y" + 1 <=? V "w$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) (
    "i" ::= V "k" - 1 ;;
    WHILE (V "i" >=? 0) (
      WHEN (BV.band 32 (V "b") (BV.shl 32 1 (V "i")) !=? 0) (
        ("$a" ::= V "obj" + 13 ;;
         ASSERT (V "obj$b" <=? V "obj" + 13 &&? V "obj" + 13 + 1 <=? V "obj$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "obj" + 14 ;;
         ASSERT (V "obj$b" <=? V "obj" + 14 &&? V "obj" + 14 + 1 <=? V "obj$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        "$v" ::= BV.bor 32 (V "c") (V "x") ;;
        "$a" ::= V "obj" + 13 ;;
        ASSERT (V "obj$b" <=? V "obj" + 13 &&? V "obj" + 13 + 1 <=? V "obj$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
      ("$a" ::= V "obj" + 14 ;;
       ASSERT (V "obj$b" <=? V "obj" + 14 &&? V "obj" + 14 + 1 <=? V "obj$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= BV.lshr 32 (V "x") 1 ;;
       "$a" ::= V "obj" + 14 ;;
       ASSERT (V "obj$b" <=? V "obj" + 14 &&? V "obj" + 14 + 1 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$a" ::= V "obj" + 14 ;;
       ASSERT (V "obj$b" <=? V "obj" + 14 &&? V "obj" + 14 + 1 <=? V "obj$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "x" ==? 0) (
        ("$v" ::= 128 ;;
         "$a" ::= V "obj" + 14 ;;
         ASSERT (V "obj$b" <=? V "obj" + 14 &&? V "obj" + 14 + 1 <=? V "obj$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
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
         "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        ("$v" ::= BV.add 64 (V "y") 1 ;;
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
        ("$a" ::= V "obj" + 13 ;;
         ASSERT (V "obj$b" <=? V "obj" + 13 &&? V "obj" + 13 + 1 <=? V "obj$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= V "c" ;;
         "$a" ::= V "w" + V "y" ;;
         ASSERT (V "w$b" <=? V "w" + V "y" &&? V "w" + V "y" + 1 <=? V "w$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "$v" ::= 0 ;;
        "$a" ::= V "obj" + 13 ;;
        ASSERT (V "obj$b" <=? V "obj" + 13 &&? V "obj" + 13 + 1 <=? V "obj$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
      "i" ::= V "i" - 1))

def put_flagBody : Cmd :=
  CALL "put_bits" [V "obj" + 0, V "obj$b", V "obj$e", 1, V "tag", V "d" + 0, V "d$b", V "d$e"]

def put_pendingBody : Cmd :=
  "k" ::= 0 ;;
  "b" ::= 0 ;;
  ("$a" ::= V "obj" + 10 ;;
   ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "x" >? 8) (
    "k" ::= 8 ;;
    ("$a" ::= V "obj" + 8 ;;
     ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    ("$a" ::= V "obj" + 10 ;;
     ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "b" ::= BV.cast 8 (BV.lshr 32 (V "y") (V "x" - 8))) (
    ("$a" ::= V "obj" + 10 ;;
     ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "obj" + 8 ;;
     ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
     "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "b" ::= BV.cast 8 (V "y")) ;;
  WHEN (V "k" >? 0) (
    CALL "put_bits" [V "obj" + 0, V "obj$b", V "obj$e", V "k", V "b", V "d" + 0, V "d$b", V "d$e"] ;;
    ("$a" ::= V "obj" + 10 ;;
     ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "$v" ::= BV.sub 32 (V "x") (V "k") ;;
    "$a" ::= V "obj" + 10 ;;
    ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  G "ret_put_pending" ::= V "k" ;;
  RET

def put_litBody : Cmd :=
  ("$a" ::= V "obj" + 2 ;;
   ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "po" ::= BV.sub 16 (V "s") 1 ;;
  CALL "in_off" [] ;;
  "io" ::= BV.cast 16 (G "ret_in_off" + V "po") ;;
  ("$a" ::= V "obj" + 1042 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "q" + V "io" ;;
   ASSERT (V "q$b" <=? V "q" + V "io" &&? V "q" + V "io" + 1 <=? V "q$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  CALL "put_bits" [V "obj" + 0, V "obj$b", V "obj$e", 8, V "c", V "d" + 0, V "d$b", V "d$e"]

def shift_windowBody : Cmd :=
  CALL "in_cap" [] ;;
  "ibs" ::= G "ret_in_cap" ;;
  ("$a" ::= V "obj" + 2 ;;
   ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "rem" ::= BV.sub 16 (V "ibs") (V "s") ;;
  "sh" ::= BV.cast 16 (V "ibs" + V "rem") ;;
  ("$a" ::= V "obj" + 1042 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "obj" + 1042 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
   "r" ::= V "$a" ;;
   "r$b" ::= V "$a" ;;
   "r$e" ::= V "$a" + V "$v") ;;
  ("r" ::= V "r" + BV.sub 64 (V "ibs") (V "rem") ;;
   "r$b" ::= V "r$b" ;;
   "r$e" ::= V "r$e") ;;
  CALL "memmove" [V "q" + 0, V "q$b", V "q$e", V "r" + 0, V "r$b", V "r$e", V "sh"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "obj" + 2 ;;
   ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$a" ::= V "obj" + 0 ;;
   ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  "$v" ::= BV.sub 64 (V "x") (BV.sub 64 (V "ibs") (V "rem")) ;;
  "$a" ::= V "obj" + 0 ;;
  ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  SKIP

def build_chainsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("ch" ::= V "obj" + 16 ;;
    "ch$b" ::= V "obj$b" ;;
    "ch$e" ::= V "obj$e") ;;
   CALL "alloca" [512] ;;
   ("lt" ::= G "ret_alloca" + 0 ;;
    "lt$b" ::= G "ret_alloca$b" ;;
    "lt$e" ::= G "ret_alloca$e") ;;
   CALL "memset" [V "lt" + 0, V "lt$b", V "lt$e", 255, 512] ;;
   ("$a" ::= V "obj" + 1042 ;;
    "$v" ::= 512 ;;
    ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
    "dt" ::= V "$a" ;;
    "dt$b" ::= V "$a" ;;
    "dt$e" ::= V "$a" + V "$v") ;;
   ("$a" ::= V "ch" + 2 ;;
    "$v" ::= 1024 ;;
    ASSERT (V "$v" >=? 0 &&? V "ch$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "ch$e") ;;
    "ix" ::= V "$a" ;;
    "ix$b" ::= V "$a" ;;
    "ix$e" ::= V "$a" + V "$v") ;;
   CALL "in_off" [] ;;
   "io" ::= G "ret_in_off" ;;
   ("$a" ::= V "obj" + 0 ;;
    ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "e" ::= BV.cast 16 (V "io" + V "x") ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "e") (
     ("$a" ::= V "dt" + V "i" ;;
      ASSERT (V "dt$b" <=? V "dt" + V "i" &&? V "dt" + V "i" + 1 <=? V "dt$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * 0) ;;
     (("$a" ::= V "lt" + 2 * V "v" ;;
       ASSERT (V "lt$b" <=? V "lt" + 2 * V "v" &&? V "lt" + 2 * V "v" + 2 <=? V "lt$e") ;;
       "lv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "lv" >=? 32768) ("lv" ::= V "lv" - 65536)) ;;
     ("$v" ::= V "lv" ;;
      "$a" ::= V "ix" + 2 * V "i" ;;
      ASSERT (V "ix$b" <=? V "ix" + 2 * V "i" &&? V "ix" + 2 * V "i" + 2 <=? V "ix$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= V "i" ;;
      "$a" ::= V "lt" + 2 * V "v" ;;
      ASSERT (V "lt$b" <=? V "lt" + 2 * V "v" &&? V "lt" + 2 * V "v" + 2 <=? V "lt$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "i" ::= BV.add 16 (V "i") 1)) ;;
  G "stk_top" ::= V "$sp"

def best_runBody : Cmd :=
  ("$a" ::= V "obj" + 1042 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "obj$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "obj$e") ;;
   "w" ::= V "$a" ;;
   "w$b" ::= V "$a" ;;
   "w$e" ::= V "$a" + V "$v") ;;
  "best" ::= 0 ;;
  "bi" ::= 65535 ;;
  "len" ::= 0 ;;
  ("np" ::= V "w" + V "e" ;;
   "np$b" ::= V "w$b" ;;
   "np$e" ::= V "w$e") ;;
  ("ch" ::= V "obj" + 16 ;;
   "ch$b" ::= V "obj$b" ;;
   "ch$e" ::= V "obj$e") ;;
  ("$a" ::= V "ch" + 2 ;;
   "$v" ::= 1024 ;;
   ASSERT (V "$v" >=? 0 &&? V "ch$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "ch$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  (("$a" ::= V "q" + 2 * V "e" ;;
    ASSERT (V "q$b" <=? V "q" + 2 * V "e" &&? V "q" + 2 * V "e" + 2 <=? V "q$e") ;;
    "pos" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   WHEN (V "pos" >=? 32768) ("pos" ::= V "pos" - 65536)) ;;
  "sst" ::= V "st" ;;
  WHEN (V "sst" >=? 32768) ("sst" ::= V "sst" - 65536) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "pos" - V "sst" >=? 0) (
    ("pp" ::= V "w" + V "pos" ;;
     "pp$b" ::= V "w$b" ;;
     "pp$e" ::= V "w$e") ;;
    "len" ::= 0 ;;
    ("$a" ::= V "pp" + V "best" ;;
     ASSERT (V "pp$b" <=? V "pp" + V "best" &&? V "pp" + V "best" + 1 <=? V "pp$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "np" + V "best" ;;
     ASSERT (V "np$b" <=? V "np" + V "best" &&? V "np" + V "best" + 1 <=? V "np$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "a" !=? V "b") (
      ("$a" ::= V "ch" + 2 ;;
       "$v" ::= 1024 ;;
       ASSERT (V "$v" >=? 0 &&? V "ch$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "ch$e") ;;
       "q" ::= V "$a" ;;
       "q$b" ::= V "$a" ;;
       "q$e" ::= V "$a" + V "$v") ;;
      ("$a" ::= V "q" + 2 * V "pos" ;;
       ASSERT (V "q$b" <=? V "q" + 2 * V "pos" &&? V "q" + 2 * V "pos" + 2 <=? V "q$e") ;;
       "pos" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "pos" >=? 32768) ("pos" ::= V "pos" - 65536)) (
      "len" ::= 1 ;;
      "go2" ::= 1 ;;
      WHILE (V "go2" ==? 1 &&? V "len" <? V "mx") (
        ("$a" ::= V "pp" + V "len" ;;
         ASSERT (V "pp$b" <=? V "pp" + V "len" &&? V "pp" + V "len" + 1 <=? V "pp$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "np" + V "len" ;;
         ASSERT (V "np$b" <=? V "np" + V "len" &&? V "np" + V "len" + 1 <=? V "np$e") ;;
         "b" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "a" !=? V "b") ("go2" ::= 0) ("len" ::= BV.add 16 (V "len") 1)) ;;
      IF (V "best" <? V "len") (
        "best" ::= V "len" ;;
        "bi" ::= BV.cast 16 (V "pos") ;;
        IF (V "len" ==? V "mx") (
          "go" ::= 0) (
          ("$a" ::= V "ch" + 2 ;;
           "$v" ::= 1024 ;;
           ASSERT (V "$v" >=? 0 &&? V "ch$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "ch$e") ;;
           "q" ::= V "$a" ;;
           "q$b" ::= V "$a" ;;
           "q$e" ::= V "$a" + V "$v") ;;
          ("$a" ::= V "q" + 2 * V "pos" ;;
           ASSERT (V "q$b" <=? V "q" + 2 * V "pos" &&? V "q" + 2 * V "pos" + 2 <=? V "q$e") ;;
           "pos" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          WHEN (V "pos" >=? 32768) ("pos" ::= V "pos" - 65536))) (
        ("$a" ::= V "ch" + 2 ;;
         "$v" ::= 1024 ;;
         ASSERT (V "$v" >=? 0 &&? V "ch$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "ch$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$a" ::= V "q" + 2 * V "pos" ;;
         ASSERT (V "q$b" <=? V "q" + 2 * V "pos" &&? V "q" + 2 * V "pos" + 2 <=? V "q$e") ;;
         "pos" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        WHEN (V "pos" >=? 32768) ("pos" ::= V "pos" - 65536)))) ;;
  "bep" ::= 13 ;;
  WHEN (BV.udiv 64 (V "bep") 8 <? V "best") (
    ("$v" ::= V "best" ;;
     "$a" ::= V "ml" + 0 ;;
     ASSERT (V "ml$b" <=? V "ml" + 0 &&? V "ml" + 0 + 2 <=? V "ml$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    G "ret_best_run" ::= BV.sub 16 (V "e") (V "bi") ;;
    RET) ;;
  G "ret_best_run" ::= 65535 ;;
  RET

def p_scanBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "in_cap" [] ;;
   "wl" ::= G "ret_in_cap" ;;
   CALL "ahead_cap" [] ;;
   "la" ::= G "ret_ahead_cap" ;;
   ("$a" ::= V "obj" + 2 ;;
    ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
    "msi" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   CALL "ending" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
   IF (G "ret_ending" !=? 0) ("fin" ::= 1) ("fin" ::= 0) ;;
   ("$a" ::= V "obj" + 0 ;;
    ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   IF (V "fin" ==? 1) ("t" ::= 1) ("t" ::= V "la") ;;
   WHEN (V "x" - V "t" <? V "msi") (
     IF (V "fin" ==? 1) (
       G "ret_p_scan" ::= 8 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       G "ret_p_scan" ::= 7 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   CALL "in_off" [] ;;
   "io" ::= G "ret_in_off" ;;
   "e" ::= BV.cast 16 (V "io" + V "msi") ;;
   "st" ::= BV.sub 16 (V "e") (V "wl") ;;
   "mp" ::= V "la" ;;
   ("$a" ::= V "obj" + 0 ;;
    ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   WHEN (V "x" - V "msi" <? V "la") (
     ("$a" ::= V "obj" + 0 ;;
      ASSERT (V "obj$b" <=? V "obj" + 0 &&? V "obj" + 0 + 2 <=? V "obj$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     "mp" ::= BV.cast 16 (V "x" - V "msi")) ;;
   CALL "alloca" [2] ;;
   ("ml" ::= G "ret_alloca" + 0 ;;
    "ml$b" ::= G "ret_alloca$b" ;;
    "ml$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "ml" + 0 ;;
    ASSERT (V "ml$b" <=? V "ml" + 0 &&? V "ml" + 0 + 2 <=? V "ml$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   CALL "best_run" [V "obj" + 0, V "obj$b", V "obj$e", V "st", V "e", V "mp", V "ml" + 0, V "ml$b", V "ml$e"] ;;
   "pos" ::= G "ret_best_run" ;;
   IF (V "pos" ==? 65535) (
     ("$a" ::= V "obj" + 2 ;;
      ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("$v" ::= BV.add 32 (V "x") 1 ;;
      "$a" ::= V "obj" + 2 ;;
      ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "obj" + 4 ;;
      ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     G "ret_p_scan" ::= 3 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     ("$v" ::= V "pos" ;;
      "$a" ::= V "obj" + 6 ;;
      ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     ("$a" ::= V "ml" + 0 ;;
      ASSERT (V "ml$b" <=? V "ml" + 0 &&? V "ml" + 0 + 2 <=? V "ml$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "obj" + 4 ;;
      ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     G "ret_p_scan" ::= 3 ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
  G "stk_top" ::= V "$sp"

def p_flagBody : Cmd :=
  CALL "has_room" [V "d" + 0, V "d$b", V "d$e"] ;;
  IF (G "ret_has_room" !=? 0) (
    ("$a" ::= V "obj" + 4 ;;
     ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (V "x" ==? 0) (
      CALL "put_flag" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e", 1] ;;
      G "ret_p_flag" ::= 4 ;;
      RET) (
      CALL "put_flag" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e", 0] ;;
      ("$a" ::= V "obj" + 6 ;;
       ASSERT (V "obj$b" <=? V "obj" + 6 &&? V "obj" + 6 + 2 <=? V "obj$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= BV.sub 32 (V "y") 1 ;;
       "$a" ::= V "obj" + 8 ;;
       ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("$v" ::= 8 ;;
       "$a" ::= V "obj" + 10 ;;
       ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_p_flag" ::= 5 ;;
      RET)) (
    G "ret_p_flag" ::= 3 ;;
    RET)

def p_litBody : Cmd :=
  CALL "has_room" [V "d" + 0, V "d$b", V "d$e"] ;;
  IF (G "ret_has_room" !=? 0) (
    CALL "put_lit" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
    G "ret_p_lit" ::= 2 ;;
    RET) (
    G "ret_p_lit" ::= 4 ;;
    RET)

def p_distBody : Cmd :=
  CALL "has_room" [V "d" + 0, V "d$b", V "d$e"] ;;
  IF (G "ret_has_room" !=? 0) (
    CALL "put_pending" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
    IF (G "ret_put_pending" >? 0) (
      G "ret_p_dist" ::= 5 ;;
      RET) (
      ("$a" ::= V "obj" + 4 ;;
       ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= BV.sub 32 (V "y") 1 ;;
       "$a" ::= V "obj" + 8 ;;
       ASSERT (V "obj$b" <=? V "obj" + 8 &&? V "obj" + 8 + 2 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("$v" ::= 4 ;;
       "$a" ::= V "obj" + 10 ;;
       ASSERT (V "obj$b" <=? V "obj" + 10 &&? V "obj" + 10 + 1 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_p_dist" ::= 6 ;;
      RET)) (
    G "ret_p_dist" ::= 5 ;;
    RET)

def p_lenBody : Cmd :=
  CALL "has_room" [V "d" + 0, V "d$b", V "d$e"] ;;
  IF (G "ret_has_room" !=? 0) (
    CALL "put_pending" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
    IF (G "ret_put_pending" >? 0) (
      G "ret_p_len" ::= 6 ;;
      RET) (
      ("$a" ::= V "obj" + 2 ;;
       ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "obj" + 4 ;;
       ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$v" ::= BV.add 32 (V "x") (V "y") ;;
       "$a" ::= V "obj" + 2 ;;
       ASSERT (V "obj$b" <=? V "obj" + 2 &&? V "obj" + 2 + 2 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      ("$v" ::= 0 ;;
       "$a" ::= V "obj" + 4 ;;
       ASSERT (V "obj$b" <=? V "obj" + 4 &&? V "obj" + 4 + 2 <=? V "obj$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       SKIP) ;;
      G "ret_p_len" ::= 2 ;;
      RET)) (
    G "ret_p_len" ::= 6 ;;
    RET)

def p_shiftBody : Cmd :=
  CALL "shift_window" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
  G "ret_p_shift" ::= 0 ;;
  RET

def p_flushBody : Cmd :=
  ("$a" ::= V "obj" + 14 ;;
   ASSERT (V "obj$b" <=? V "obj" + 14 &&? V "obj" + 14 + 1 <=? V "obj$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "x" ==? 128) (
    G "ret_p_flush" ::= 9 ;;
    RET) (
    CALL "has_room" [V "d" + 0, V "d$b", V "d$e"] ;;
    IF (G "ret_has_room" !=? 0) (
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
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      ("$v" ::= BV.add 64 (V "y") 1 ;;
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
      ("$a" ::= V "obj" + 13 ;;
       ASSERT (V "obj$b" <=? V "obj" + 13 &&? V "obj" + 13 + 1 <=? V "obj$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= V "c" ;;
       "$a" ::= V "w" + V "y" ;;
       ASSERT (V "w$b" <=? V "w" + V "y" &&? V "w" + V "y" + 1 <=? V "w$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_p_flush" ::= 9 ;;
      RET) (
      G "ret_p_flush" ::= 8 ;;
      RET))

def pack_drainBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (WHEN (V "obj" ==? 0 ||? V "ob" ==? 0 ||? V "olen" ==? 0) (
     G "ret_pack_drain" ::= -1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "cap" ==? 0) (
     G "ret_pack_drain" ::= -2 ;;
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
     ("$a" ::= V "obj" + 12 ;;
      ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
      "s0" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "s0" ==? 0) (
       G "ret_pack_drain" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       IF (V "s0" ==? 1) (
         CALL "build_chains" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
         "$v" ::= 2 ;;
         "$a" ::= V "obj" + 12 ;;
         ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) (
         IF (V "s0" ==? 2) (
           CALL "p_scan" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
           "$v" ::= G "ret_p_scan" ;;
           "$a" ::= V "obj" + 12 ;;
           ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) (
           IF (V "s0" ==? 3) (
             CALL "p_flag" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
             "$v" ::= G "ret_p_flag" ;;
             "$a" ::= V "obj" + 12 ;;
             ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) (
             IF (V "s0" ==? 4) (
               CALL "p_lit" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
               "$v" ::= G "ret_p_lit" ;;
               "$a" ::= V "obj" + 12 ;;
               ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) (
               IF (V "s0" ==? 5) (
                 CALL "p_dist" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
                 "$v" ::= G "ret_p_dist" ;;
                 "$a" ::= V "obj" + 12 ;;
                 ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) (
                 IF (V "s0" ==? 6) (
                   CALL "p_len" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
                   "$v" ::= G "ret_p_len" ;;
                   "$a" ::= V "obj" + 12 ;;
                   ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) (
                   IF (V "s0" ==? 7) (
                     CALL "p_shift" [V "obj" + 0, V "obj$b", V "obj$e"] ;;
                     "$v" ::= G "ret_p_shift" ;;
                     "$a" ::= V "obj" + 12 ;;
                     ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                     SKIP) (
                     IF (V "s0" ==? 8) (
                       (CALL "p_flush" [V "obj" + 0, V "obj$b", V "obj$e", V "d" + 0, V "d$b", V "d$e"] ;;
                        "$v" ::= G "ret_p_flush" ;;
                        "$a" ::= V "obj" + 12 ;;
                        ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                        SKIP) ;;
                       G "ret_pack_drain" ::= 0 ;;
                       G "stk_top" ::= V "$sp" ;;
                       RET) (
                       IF (V "s0" ==? 9) (
                         G "ret_pack_drain" ::= 0 ;;
                         G "stk_top" ::= V "$sp" ;;
                         RET) (
                         G "ret_pack_drain" ::= -2 ;;
                         G "stk_top" ::= V "$sp" ;;
                         RET)))))))))) ;;
     ("$a" ::= V "obj" + 12 ;;
      ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
      "s" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "s" ==? V "s0") (
       ("$a" ::= V "olen" + 0 ;;
        ASSERT (V "olen$b" <=? V "olen" + 0 &&? V "olen" + 0 + 8 <=? V "olen$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       WHEN (V "x" ==? V "cap") (
         G "ret_pack_drain" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)))) ;;
  G "stk_top" ::= V "$sp"

def pack_endBody : Cmd :=
  WHEN (V "obj" ==? 0) (
    G "ret_pack_end" ::= -1 ;;
    RET) ;;
  ("$a" ::= V "obj" + 11 ;;
   ASSERT (V "obj$b" <=? V "obj" + 11 &&? V "obj" + 11 + 1 <=? V "obj$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.bor 32 (V "f") 1 ;;
   "$a" ::= V "obj" + 11 ;;
   ASSERT (V "obj$b" <=? V "obj" + 11 &&? V "obj" + 11 + 1 <=? V "obj$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "obj" + 12 ;;
   ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "s" ==? 0) (
    "$v" ::= 1 ;;
    "$a" ::= V "obj" + 12 ;;
    ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  ("$a" ::= V "obj" + 12 ;;
   ASSERT (V "obj$b" <=? V "obj" + 12 &&? V "obj" + 12 + 1 <=? V "obj$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "s" ==? 9) (
    G "ret_pack_end" ::= 0 ;;
    RET) (
    G "ret_pack_end" ::= 1 ;;
    RET)

/-- The packer of the library code over the whole input:
feed what fits, call the end once everything is fed, then drain into a constant
`CHUNK_OUT`-byte buffer until a drain stops returning 1; repeat until all is fed.
Then the end call and, if it returns 1, more drains and the end call again.
The output is folded into a 32-bit hash (`mix`). A negative feed or drain
result stops the loop (`h_stop`). The count is one 8-byte stack cell; the C's
`do { ... } while (r == 1)` runs while `h_more` is 1. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_in_cap" : GVar), ("ret_in_off" : GVar), ("ret_ahead_cap" : GVar), ("ret_ending" : GVar), ("ret_has_room" : GVar), ("ret_pack_feed" : GVar), ("ret_put_pending" : GVar), ("ret_best_run" : GVar), ("ret_p_scan" : GVar), ("ret_p_flag" : GVar), ("ret_p_lit" : GVar), ("ret_p_dist" : GVar), ("ret_p_len" : GVar), ("ret_p_shift" : GVar), ("ret_p_flush" : GVar), ("ret_pack_drain" : GVar), ("ret_pack_end" : GVar), ("ret_mix" : GVar), ("h_m" : GVar), ("h_sunk" : GVar), ("h_total" : GVar), ("h_h" : GVar), ("h_sres" : GVar), ("h_pres" : GVar), ("h_fres" : GVar), ("h_stop" : GVar), ("h_c" : GVar), ("h_more" : GVar), ("g_obj" : GVar), ("g_obj$b" : GVar), ("g_obj$e" : GVar), ("h_cnt" : GVar), ("h_cnt$b" : GVar), ("h_cnt$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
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
    (("in_cap", proc [] ["$a", "$v"] in_capBody) : PName × Proc),
    (("in_off", proc [] ["$a", "$v"] in_offBody) : PName × Proc),
    (("ahead_cap", proc [] ["$a", "$v"] ahead_capBody) : PName × Proc),
    (("ending", proc ["obj", "obj$b", "obj$e"] ["f", "$a", "$v"] endingBody) : PName × Proc),
    (("has_room", proc ["d", "d$b", "d$e"] ["x", "y", "p", "p$b", "p$e", "$a", "$v"] has_roomBody) : PName × Proc),
    (("pack_reset", proc ["obj", "obj$b", "obj$e"] ["ws", "q", "q$b", "q$e", "$a", "$v"] pack_resetBody) : PName × Proc),
    (("pack_feed", proc ["obj", "obj$b", "obj$e", "src", "src$b", "src$e", "sz", "got", "got$b", "got$e"] ["s", "x", "wo", "c", "rem", "cp", "q", "q$b", "q$e", "$a", "$v"] pack_feedBody) : PName × Proc),
    (("put_bits", proc ["obj", "obj$b", "obj$e", "k", "b", "d", "d$b", "d$e"] ["t", "x", "y", "c", "i", "w", "w$b", "w$e", "p", "p$b", "p$e", "$a", "$v"] put_bitsBody) : PName × Proc),
    (("put_flag", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e", "tag"] ["$a", "$v"] put_flagBody) : PName × Proc),
    (("put_pending", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e"] ["k", "b", "x", "y", "$a", "$v"] put_pendingBody) : PName × Proc),
    (("put_lit", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e"] ["s", "po", "io", "c", "q", "q$b", "q$e", "$a", "$v"] put_litBody) : PName × Proc),
    (("shift_window", proc ["obj", "obj$b", "obj$e"] ["ibs", "s", "rem", "sh", "x", "q", "q$b", "q$e", "r", "r$b", "r$e", "$a", "$v"] shift_windowBody) : PName × Proc),
    (("build_chains", proc ["obj", "obj$b", "obj$e"] [("io" : Var), ("x" : Var), ("e" : Var), ("i" : Var), ("v" : Var), ("lv" : Var), ("ch" : Var), ("ch$b" : Var), ("ch$e" : Var), ("lt" : Var), ("lt$b" : Var), ("lt$e" : Var), ("dt" : Var), ("dt$b" : Var), ("dt$e" : Var), ("ix" : Var), ("ix$b" : Var), ("ix$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] build_chainsBody) : PName × Proc),
    (("best_run", proc ["obj", "obj$b", "obj$e", "st", "e", "mx", "ml", "ml$b", "ml$e"] [("best" : Var), ("bi" : Var), ("len" : Var), ("pos" : Var), ("sst" : Var), ("a" : Var), ("b" : Var), ("go" : Var), ("go2" : Var), ("bep" : Var), ("w" : Var), ("w$b" : Var), ("w$e" : Var), ("np" : Var), ("np$b" : Var), ("np$e" : Var), ("ch" : Var), ("ch$b" : Var), ("ch$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("pp" : Var), ("pp$b" : Var), ("pp$e" : Var), ("$a" : Var), ("$v" : Var)] best_runBody) : PName × Proc),
    (("p_scan", proc ["obj", "obj$b", "obj$e"] [("wl" : Var), ("la" : Var), ("msi" : Var), ("fin" : Var), ("x" : Var), ("t" : Var), ("io" : Var), ("e" : Var), ("st" : Var), ("mp" : Var), ("pos" : Var), ("ml" : Var), ("ml$b" : Var), ("ml$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] p_scanBody) : PName × Proc),
    (("p_flag", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e"] ["x", "y", "$a", "$v"] p_flagBody) : PName × Proc),
    (("p_lit", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e"] ["$a", "$v"] p_litBody) : PName × Proc),
    (("p_dist", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e"] ["y", "$a", "$v"] p_distBody) : PName × Proc),
    (("p_len", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e"] ["x", "y", "$a", "$v"] p_lenBody) : PName × Proc),
    (("p_shift", proc ["obj", "obj$b", "obj$e"] ["$a", "$v"] p_shiftBody) : PName × Proc),
    (("p_flush", proc ["obj", "obj$b", "obj$e", "d", "d$b", "d$e"] ["x", "y", "c", "w", "w$b", "w$e", "p", "p$b", "p$e", "$a", "$v"] p_flushBody) : PName × Proc),
    (("pack_drain", proc ["obj", "obj$b", "obj$e", "ob", "ob$b", "ob$e", "cap", "olen", "olen$b", "olen$e"] ["s0", "s", "x", "go", "d", "d$b", "d$e", "$a", "$v", "$sp"] pack_drainBody) : PName × Proc),
    (("pack_end", proc ["obj", "obj$b", "obj$e"] ["f", "s", "$a", "$v"] pack_endBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T400
