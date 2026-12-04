/-
  memsafe benchmark `memsafe_2257`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T2257Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND NCSA
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T2257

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
  (CALL "malloc" [16384] ;;
   (G "h_log" ::= G "ret_malloc" + 0 ;;
    G "h_log$b" ::= G "ret_malloc$b" ;;
    G "h_log$e" ::= G "ret_malloc$e") ;;
   G "h_nl" ::= 0) ;;
  G "h_p" ::= 0 ;;
  CALL "malloc" [516] ;;
  (G "h_ss" ::= G "ret_malloc" + 0 ;;
   G "h_ss$b" ::= G "ret_malloc$b" ;;
   G "h_ss$e" ::= G "ret_malloc$e") ;;
  CALL "ss_init" [G "h_ss" + 0, G "h_ss$b", G "h_ss$e"] ;;
  WHILE (G "h_p" + 5 <=? G "$n") (
    IF (G "h_p" <? G "$n") (
      ("$a" ::= G "$in" + G "h_p" ;;
       ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
       G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_p" ::= G "h_p" + 1) (
      G "h_b" ::= 0) ;;
    G "h_c" ::= G "h_b" ;;
    G "h_v" ::= 0 ;;
    G "h_i" ::= 0 ;;
    G "h_m" ::= 1 ;;
    WHILE (G "h_i" <? 4) (
      IF (G "h_p" <? G "$n") (
        ("$a" ::= G "$in" + G "h_p" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
         G "h_b" ::= A "mem" (V "$a") + 256 * 0) ;;
        G "h_p" ::= G "h_p" + 1) (
        G "h_b" ::= 0) ;;
      G "h_v" ::= G "h_v" + G "h_b" * G "h_m" ;;
      G "h_m" ::= G "h_m" * 256 ;;
      G "h_i" ::= G "h_i" + 1) ;;
    G "h_c" ::= G "h_c" % 5 ;;
    IF (G "h_c" ==? 0) (
      G "h_t" ::= G "h_v" ;;
      (G "h_t" ::= BV.cast 32 (G "h_t") ;;
       WHEN (G "h_t" >=? 2147483648) (G "h_t" ::= G "h_t" - 4294967296)) ;;
      CALL "num_s32_dec" [G "h_ss" + 0, G "h_ss$b", G "h_ss$e", G "h_t"]) (
      IF (G "h_c" ==? 1) (
        G "h_t" ::= G "h_v" ;;
        (G "h_t" ::= BV.cast 32 (G "h_t") ;;
         WHEN (G "h_t" >=? 2147483648) (G "h_t" ::= G "h_t" - 4294967296)) ;;
        CALL "num_s32b" [G "h_ss" + 0, G "h_ss$b", G "h_ss$e", G "h_t"]) (
        IF (G "h_c" ==? 2) (
          G "h_t" ::= G "h_v" ;;
          (G "h_t" ::= BV.cast 32 (G "h_t") ;;
           WHEN (G "h_t" >=? 2147483648) (G "h_t" ::= G "h_t" - 4294967296)) ;;
          CALL "num_s32" [G "h_ss" + 0, G "h_ss$b", G "h_ss$e", G "h_t"]) (
          IF (G "h_c" ==? 3) (
            CALL "num_u32b" [G "h_ss" + 0, G "h_ss$b", G "h_ss$e", G "h_v"]) (
            WHEN (G "h_c" ==? 4) (
              CALL "num_u32" [G "h_ss" + 0, G "h_ss$b", G "h_ss$e", G "h_v"]))))) ;;
    (("$a" ::= G "h_ss" + 512 ;;
      ASSERT (G "h_ss$b" <=? G "h_ss" + 512 &&? G "h_ss" + 512 + 4 <=? G "h_ss$e") ;;
      G "h_w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (G "h_w" >=? 2147483648) (G "h_w" ::= G "h_w" - 4294967296)) ;;
    WHEN (G "h_nl" <? 2048) (
      ("$v" ::= BV.cast 64 (G "h_w") ;;
       "$a" ::= G "h_log" + 8 * G "h_nl" ;;
       ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      G "h_nl" ::= G "h_nl" + 1)) ;;
  WHEN (G "h_nl" <? 2048) (
    ("$v" ::= BV.cast 64 (Expr.lit (-4611686018427387904)) ;;
     "$a" ::= G "h_log" + 8 * G "h_nl" ;;
     ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    G "h_nl" ::= G "h_nl" + 1) ;;
  WHEN (G "h_nl" <? 2048) (
    ("$v" ::= BV.cast 64 (G "h_ss") ;;
     "$a" ::= G "h_log" + 8 * G "h_nl" ;;
     ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    G "h_nl" ::= G "h_nl" + 1)

def ss_initBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "ss" + 512 ;;
   ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "ss" + 0 ;;
  ASSERT (V "ss$b" <=? V "ss" + 0 &&? V "ss" + 0 + 1 <=? V "ss$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def fmt_beginBody : Cmd :=
  (("$a" ::= V "ss" + 512 ;;
    ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
    "ix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ix" >=? 2147483648) ("ix" ::= V "ix" - 4294967296)) ;;
  G "f_room" ::= BV.sub 64 512 (V "ix" + 1) ;;
  (("$a" ::= V "ss" + 512 ;;
    ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
    "ix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ix" >=? 2147483648) ("ix" ::= V "ix" - 4294967296)) ;;
  ("$a" ::= V "ss" + 0 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "ss$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "ss$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  (G "f_dst" ::= V "q" + V "ix" ;;
   G "f_dst$b" ::= V "q$b" ;;
   G "f_dst$e" ::= V "q$e") ;;
  G "f_cnt" ::= 0

def fmt_charBody : Cmd :=
  WHEN (G "f_room" >? 0 &&? G "f_cnt" <? G "f_room" - 1) (
    "$v" ::= V "c" ;;
    "$a" ::= G "f_dst" + G "f_cnt" ;;
    ASSERT (G "f_dst$b" <=? G "f_dst" + G "f_cnt" &&? G "f_dst" + G "f_cnt" + 1 <=? G "f_dst$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  G "f_cnt" ::= G "f_cnt" + 1

def fmt_endBody : Cmd :=
  WHEN (G "f_room" >? 0) (
    IF (G "f_cnt" <? G "f_room" - 1) (
      "$v" ::= 0 ;;
      "$a" ::= G "f_dst" + G "f_cnt" ;;
      ASSERT (G "f_dst$b" <=? G "f_dst" + G "f_cnt" &&? G "f_dst" + G "f_cnt" + 1 <=? G "f_dst$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      "$v" ::= 0 ;;
      "$a" ::= G "f_dst" + (G "f_room" - 1) ;;
      ASSERT (G "f_dst$b" <=? G "f_dst" + (G "f_room" - 1) &&? G "f_dst" + (G "f_room" - 1) + 1 <=? G "f_dst$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP)) ;;
  (("$a" ::= V "ss" + 512 ;;
    ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
    "ix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ix" >=? 2147483648) ("ix" ::= V "ix" - 4294967296)) ;;
  WHEN (V "ix" + G "f_cnt" + 1 >? 512) RET ;;
  (("$a" ::= V "ss" + 512 ;;
    ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
    "ix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "ix" >=? 2147483648) ("ix" ::= V "ix" - 4294967296)) ;;
  "$v" ::= V "ix" + G "f_cnt" ;;
  "$a" ::= V "ss" + 512 ;;
  ASSERT (V "ss$b" <=? V "ss" + 512 &&? V "ss" + 512 + 4 <=? V "ss$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def fmt_numBody : Cmd :=
  "nd" ::= 1 ;;
  "p" ::= 1 ;;
  WHILE (V "b" <=? V "v" / V "p") (
    "p" ::= V "p" * V "b" ;;
    "nd" ::= V "nd" + 1) ;;
  WHILE (V "nd" <? V "w") (
    CALL "fmt_char" [V "pad"] ;;
    "w" ::= V "w" - 1) ;;
  WHILE (V "p" >? 0) (
    "d" ::= V "v" / V "p" % V "b" ;;
    IF (V "d" <? 10) (CALL "fmt_char" [48 + V "d"]) (CALL "fmt_char" [87 + V "d"]) ;;
    "p" ::= V "p" / V "b")

def num_s32_decBody : Cmd :=
  IF (V "v" >=? 0) (
    CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
    ((CALL "fmt_char" [35] ;;
      SKIP) ;;
     CALL "fmt_num" [V "v", 10, 0, 48]) ;;
    CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
    IF (V "v" ==? (Expr.lit (-2147483648))) (
      CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
      ((CALL "fmt_char" [35] ;;
        CALL "fmt_char" [45] ;;
        SKIP) ;;
       CALL "fmt_num" [BV.cast 32 (V "v"), 10, 0, 48]) ;;
      CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
      CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
      ((CALL "fmt_char" [35] ;;
        CALL "fmt_char" [45] ;;
        SKIP) ;;
       CALL "fmt_num" [BV.cast 32 (-V "v"), 10, 0, 48]) ;;
      CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]))

def num_s32bBody : Cmd :=
  IF (V "v" >=? 0) (
    IF (V "v" >? 9) (
      CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
      ((CALL "fmt_char" [35] ;;
        CALL "fmt_char" [48] ;;
        CALL "fmt_char" [120] ;;
        SKIP) ;;
       CALL "fmt_num" [V "v", 16, 0, 48]) ;;
      CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
      CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
      ((CALL "fmt_char" [35] ;;
        SKIP) ;;
       CALL "fmt_num" [V "v", 10, 0, 48]) ;;
      CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"])) (
    IF (V "v" <? -9) (
      IF (V "v" ==? (Expr.lit (-2147483648))) (
        CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
        ((CALL "fmt_char" [35] ;;
          CALL "fmt_char" [45] ;;
          CALL "fmt_char" [48] ;;
          CALL "fmt_char" [120] ;;
          SKIP) ;;
         CALL "fmt_num" [BV.cast 32 (V "v"), 16, 0, 48]) ;;
        CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
        CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
        ((CALL "fmt_char" [35] ;;
          CALL "fmt_char" [45] ;;
          CALL "fmt_char" [48] ;;
          CALL "fmt_char" [120] ;;
          SKIP) ;;
         CALL "fmt_num" [BV.cast 32 (-V "v"), 16, 0, 48]) ;;
        CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"])) (
      CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
      ((CALL "fmt_char" [35] ;;
        CALL "fmt_char" [45] ;;
        SKIP) ;;
       CALL "fmt_num" [-V "v", 10, 0, 48]) ;;
      CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]))

def num_s32Body : Cmd :=
  IF (V "v" >=? 0) (
    IF (V "v" >? 9) (
      CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
      ((CALL "fmt_char" [48] ;;
        CALL "fmt_char" [120] ;;
        SKIP) ;;
       CALL "fmt_num" [V "v", 16, 0, 48]) ;;
      CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
      CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
      (SKIP ;;
       CALL "fmt_num" [V "v", 10, 0, 48]) ;;
      CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"])) (
    IF (V "v" <? -9) (
      IF (V "v" ==? (Expr.lit (-2147483648))) (
        CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
        ((CALL "fmt_char" [45] ;;
          CALL "fmt_char" [48] ;;
          CALL "fmt_char" [120] ;;
          SKIP) ;;
         CALL "fmt_num" [BV.cast 32 (V "v"), 16, 0, 48]) ;;
        CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
        CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
        ((CALL "fmt_char" [45] ;;
          CALL "fmt_char" [48] ;;
          CALL "fmt_char" [120] ;;
          SKIP) ;;
         CALL "fmt_num" [BV.cast 32 (-V "v"), 16, 0, 48]) ;;
        CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"])) (
      CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
      ((CALL "fmt_char" [45] ;;
        SKIP) ;;
       CALL "fmt_num" [-V "v", 10, 0, 48]) ;;
      CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]))

def num_u32bBody : Cmd :=
  IF (V "v" >? 9) (
    CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
    ((CALL "fmt_char" [35] ;;
      CALL "fmt_char" [48] ;;
      CALL "fmt_char" [120] ;;
      SKIP) ;;
     CALL "fmt_num" [V "v", 16, 0, 48]) ;;
    CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
    CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
    ((CALL "fmt_char" [35] ;;
      SKIP) ;;
     CALL "fmt_num" [V "v", 10, 0, 48]) ;;
    CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"])

def num_u32Body : Cmd :=
  IF (V "v" >? 9) (
    CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
    ((CALL "fmt_char" [48] ;;
      CALL "fmt_char" [120] ;;
      SKIP) ;;
     CALL "fmt_num" [V "v", 16, 0, 48]) ;;
    CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"]) (
    CALL "fmt_begin" [V "O" + 0, V "O$b", V "O$e"] ;;
    (SKIP ;;
     CALL "fmt_num" [V "v", 10, 0, 48]) ;;
    CALL "fmt_end" [V "O" + 0, V "O$b", V "O$e"])

/-- 32-bit number printers into a text stream: per
five input bytes a selector and a little-endian 32-bit value, printed in
decimal after `#`, or signed or unsigned with or without `#`: decimal up
to 9 in magnitude, hexadecimal beyond. The harness logs the index after
each value, then the text. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_nl" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar), ("h_n" : GVar), ("h_i" : GVar), ("h_k" : GVar), ("h_v" : GVar), ("h_empty" : GVar), ("h_h" : GVar), ("h_h$b" : GVar), ("h_h$e" : GVar), ("h_o" : GVar), ("h_o$b" : GVar), ("h_o$e" : GVar), ("h_x" : GVar), ("h_x$b" : GVar), ("h_x$e" : GVar), ("h_r" : GVar), ("h_r$b" : GVar), ("h_r$e" : GVar), ("h_off" : GVar), ("h_cnt" : GVar), ("h_go" : GVar), ("h_s" : GVar), ("h_sel" : GVar), ("h_det" : GVar), ("h_mode" : GVar), ("h_sz" : GVar), ("h_sz$b" : GVar), ("h_sz$e" : GVar), ("h_ss" : GVar), ("h_ss$b" : GVar), ("h_ss$e" : GVar), ("ret_rec_code" : GVar), ("ret_rec_pub" : GVar), ("ret_rec_nargs" : GVar), ("ret_arg_used" : GVar), ("ret_arg_is_r" : GVar), ("ret_arg_is_k" : GVar), ("ret_arg_r" : GVar), ("ret_arg_k" : GVar), ("ret_rec_arg" : GVar), ("ret_rec_arg$b" : GVar), ("ret_rec_arg$e" : GVar), ("ret_spare_r" : GVar), ("ret_spare_r$b" : GVar), ("ret_spare_r$e" : GVar), ("ret_spare_k" : GVar), ("ret_spare_k$b" : GVar), ("ret_spare_k$e" : GVar), ("ret_name_of" : GVar), ("ret_name_of$b" : GVar), ("ret_name_of$e" : GVar), ("f_room" : GVar), ("f_cnt" : GVar), ("f_dst" : GVar), ("f_dst$b" : GVar), ("f_dst$e" : GVar), ("ret_count16" : GVar), ("ret_count8" : GVar), ("ret_has8" : GVar), ("ret_has16" : GVar), ("ret_enc_find" : GVar), ("ret_in_word" : GVar), ("ret_in_half" : GVar), ("ret_map_find" : GVar), ("ret_pos_of" : GVar), ("ret_zs_cmp" : GVar), ("ret_id_of" : GVar), ("ret_arg_tied" : GVar), ("ret_arg_ties" : GVar), ("ret_op_kind" : GVar), ("ret_op_access" : GVar), ("ret_od_cond" : GVar), ("ret_od_opt" : GVar), ("ret_od_tied" : GVar), ("ret_od_rule" : GVar), ("ret_rec_has_cond" : GVar), ("ret_dl_val" : GVar), ("ret_dl_step" : GVar), ("ret_dl_live" : GVar), ("ret_cls_has" : GVar), ("ret_sub_of" : GVar), ("ret_super_of" : GVar), ("ret_str_dup" : GVar), ("ret_str_dup$b" : GVar), ("ret_str_dup$e" : GVar), ("ret_ids_table" : GVar), ("ret_ids_table$b" : GVar), ("ret_ids_table$e" : GVar), ("ret_cls_at" : GVar), ("ret_cls_at$b" : GVar), ("ret_cls_at$e" : GVar), ("h_p" : GVar), ("h_b" : GVar), ("h_a" : GVar), ("h_c" : GVar), ("h_t" : GVar), ("h_u" : GVar), ("h_w" : GVar), ("h_m" : GVar), ("h_d" : GVar), ("h_q1" : GVar), ("h_q1$b" : GVar), ("h_q1$e" : GVar), ("h_q2" : GVar), ("h_q2$b" : GVar), ("h_q2$e" : GVar), ("h_q3" : GVar), ("h_q3$b" : GVar), ("h_q3$e" : GVar), ("h_q4" : GVar), ("h_q4$b" : GVar), ("h_q4$e" : GVar), ("h_q5" : GVar), ("h_q5$b" : GVar), ("h_q5$e" : GVar)]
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
    (("main", proc [] ["$a", "$v"] mainBody) : PName × Proc),
    (("ss_init", proc ["ss", "ss$b", "ss$e"] ["$a", "$v"] ss_initBody) : PName × Proc),
    (("fmt_begin", proc ["ss", "ss$b", "ss$e"] ["ix", "q", "q$b", "q$e", "$a", "$v"] fmt_beginBody) : PName × Proc),
    (("fmt_char", proc ["c"] ["$a", "$v"] fmt_charBody) : PName × Proc),
    (("fmt_end", proc ["ss", "ss$b", "ss$e"] ["ix", "$a", "$v"] fmt_endBody) : PName × Proc),
    (("fmt_num", proc ["v", "b", "w", "pad"] ["nd", "p", "d", "$a", "$v"] fmt_numBody) : PName × Proc),
    (("num_s32_dec", proc ["O", "O$b", "O$e", "v"] ["$a", "$v"] num_s32_decBody) : PName × Proc),
    (("num_s32b", proc ["O", "O$b", "O$e", "v"] ["$a", "$v"] num_s32bBody) : PName × Proc),
    (("num_s32", proc ["O", "O$b", "O$e", "v"] ["$a", "$v"] num_s32Body) : PName × Proc),
    (("num_u32b", proc ["O", "O$b", "O$e", "v"] ["$a", "$v"] num_u32bBody) : PName × Proc),
    (("num_u32", proc ["O", "O$b", "O$e", "v"] ["$a", "$v"] num_u32Body) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `65536` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 65536 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T2257
