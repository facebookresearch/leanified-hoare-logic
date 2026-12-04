/-
  memsafe benchmark `memsafe_205`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T205Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T205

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
  (CALL "galloc" [40] ;;
   (G "g_pool" ::= G "ret_galloc" + 0 ;;
    G "g_pool$b" ::= G "ret_galloc$b" ;;
    G "g_pool$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_pool" + 8 ;;
    ASSERT (G "g_pool$b" <=? G "g_pool" + 8 &&? G "g_pool" + 8 + 8 <=? G "g_pool$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_pool" + (8 + 8) ;;
    ASSERT (G "g_pool$b" <=? G "g_pool" + (8 + 8) &&? G "g_pool" + (8 + 8) + 8 <=? G "g_pool$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_pool" + (8 + 16) ;;
    ASSERT (G "g_pool$b" <=? G "g_pool" + (8 + 16) &&? G "g_pool" + (8 + 16) + 8 <=? G "g_pool$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   "$v" ::= 4 ;;
   "$a" ::= G "g_pool" + (8 + 24) ;;
   ASSERT (G "g_pool$b" <=? G "g_pool" + (8 + 24) &&? G "g_pool" + (8 + 24) + 8 <=? G "g_pool$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "h_kind" ::= 0 ;;
  G "h_short" ::= 0 ;;
  IF (G "$n" <? 9) (
    G "h_short" ::= 1) (
    CALL "pool_default" [] ;;
    (G "h_pool" ::= G "ret_pool_default" + 0 ;;
     G "h_pool$b" ::= G "ret_pool_default$b" ;;
     G "h_pool$e" ::= G "ret_pool_default$e") ;;
    CALL "malloc" [16] ;;
    (G "h_pre" ::= G "ret_malloc" + 0 ;;
     G "h_pre$b" ::= G "ret_malloc$b" ;;
     G "h_pre$e" ::= G "ret_malloc$e") ;;
    CALL "parse_prelude" [G "h_pre" + 0, G "h_pre$b", G "h_pre$e", G "$in" + 0, G "$in$b", G "$in$e"] ;;
    (G "h_pl" ::= G "$in" + 9 ;;
     G "h_pl$b" ::= G "$in$b" ;;
     G "h_pl$e" ::= G "$in$e") ;;
    G "h_len" ::= G "$n" - 9 ;;
    ("$a" ::= G "h_pre" + 12 ;;
     ASSERT (G "h_pre$b" <=? G "h_pre" + 12 &&? G "h_pre" + 12 + 1 <=? G "h_pre$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "t" ==? 4) (
      WHEN (BV.urem 64 (G "h_len") 6 ==? 0) (
        CALL "malloc" [8] ;;
        (G "h_iv" ::= G "ret_malloc" + 0 ;;
         G "h_iv$b" ::= G "ret_malloc$b" ;;
         G "h_iv$e" ::= G "ret_malloc$e") ;;
        CALL "malloc" [8] ;;
        (G "h_niv" ::= G "ret_malloc" + 0 ;;
         G "h_niv$b" ::= G "ret_malloc$b" ;;
         G "h_niv$e" ::= G "ret_malloc$e") ;;
        CALL "parse_pairs" [G "h_iv" + 0, G "h_iv$b", G "h_iv$e", G "h_niv" + 0, G "h_niv$b", G "h_niv$e", G "h_pl" + 0, G "h_pl$b", G "h_pl$e", G "h_len", G "h_pool" + 0, G "h_pool$b", G "h_pool$e"] ;;
        G "h_rv" ::= G "ret_parse_pairs" ;;
        G "h_kind" ::= 4)) (
      ("$a" ::= G "h_pre" + 12 ;;
       ASSERT (G "h_pre$b" <=? G "h_pre" + 12 &&? G "h_pre" + 12 + 1 <=? G "h_pre$e") ;;
       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "t" ==? 7) (
        WHEN (G "h_len" >=? 8) (
          CALL "malloc" [48] ;;
          (G "h_rec" ::= G "ret_malloc" + 0 ;;
           G "h_rec$b" ::= G "ret_malloc$b" ;;
           G "h_rec$e" ::= G "ret_malloc$e") ;;
          CALL "parse_final2" [G "h_rec" + 0, G "h_rec$b", G "h_rec$e", G "h_pl" + 0, G "h_pl$b", G "h_pl$e", G "h_len", G "h_pool" + 0, G "h_pool$b", G "h_pool$e"] ;;
          G "h_rv" ::= G "ret_parse_final2" ;;
          G "h_kind" ::= 7)) (
        ("$a" ::= G "h_pre" + 12 ;;
         ASSERT (G "h_pre$b" <=? G "h_pre" + 12 &&? G "h_pre" + 12 + 1 <=? G "h_pre$e") ;;
         "t" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "t" ==? 10) (
          CALL "malloc" [24] ;;
          (G "h_rec" ::= G "ret_malloc" + 0 ;;
           G "h_rec$b" ::= G "ret_malloc$b" ;;
           G "h_rec$e" ::= G "ret_malloc$e") ;;
          CALL "malloc" [32] ;;
          (G "h_body" ::= G "ret_malloc" + 0 ;;
           G "h_body$b" ::= G "ret_malloc$b" ;;
           G "h_body$e" ::= G "ret_malloc$e") ;;
          ("$v" ::= G "h_body" ;;
           "$a" ::= G "h_rec" + 16 ;;
           ASSERT (G "h_rec$b" <=? G "h_rec" + 16 &&? G "h_rec" + 16 + 8 <=? G "h_rec$e") ;;
           "mbase"⟦V "$a"⟧ ::= G "h_body$b" ;;
           "mend"⟦V "$a"⟧ ::= G "h_body$e" ;;
           "mem"⟦V "$a"⟧ ::= V "$v" ;;
           "mem"⟦V "$a" + 1⟧ ::= 0 ;;
           "mem"⟦V "$a" + 2⟧ ::= 0 ;;
           "mem"⟦V "$a" + 3⟧ ::= 0 ;;
           "mem"⟦V "$a" + 4⟧ ::= 0 ;;
           "mem"⟦V "$a" + 5⟧ ::= 0 ;;
           "mem"⟦V "$a" + 6⟧ ::= 0 ;;
           "mem"⟦V "$a" + 7⟧ ::= 0 ;;
           SKIP) ;;
          CALL "parse_alt2" [G "h_rec" + 0, G "h_rec$b", G "h_rec$e", G "h_pl" + 0, G "h_pl$b", G "h_pl$e", G "h_len", G "h_pool" + 0, G "h_pool$b", G "h_pool$e"] ;;
          G "h_rv" ::= G "ret_parse_alt2" ;;
          G "h_kind" ::= 10) (
          ("$a" ::= G "h_pre" + 12 ;;
           ASSERT (G "h_pre$b" <=? G "h_pre" + 12 &&? G "h_pre" + 12 + 1 <=? G "h_pre$e") ;;
           "t" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "t" ==? 16) (
            WHEN (G "h_len" >=? 4) (
              CALL "malloc" [24] ;;
              (G "h_rec" ::= G "ret_malloc" + 0 ;;
               G "h_rec$b" ::= G "ret_malloc$b" ;;
               G "h_rec$e" ::= G "ret_malloc$e") ;;
              CALL "malloc" [24] ;;
              (G "h_body" ::= G "ret_malloc" + 0 ;;
               G "h_body$b" ::= G "ret_malloc$b" ;;
               G "h_body$e" ::= G "ret_malloc$e") ;;
              ("$v" ::= G "h_body" ;;
               "$a" ::= G "h_rec" + 16 ;;
               ASSERT (G "h_rec$b" <=? G "h_rec" + 16 &&? G "h_rec" + 16 + 8 <=? G "h_rec$e") ;;
               "mbase"⟦V "$a"⟧ ::= G "h_body$b" ;;
               "mend"⟦V "$a"⟧ ::= G "h_body$e" ;;
               "mem"⟦V "$a"⟧ ::= V "$v" ;;
               "mem"⟦V "$a" + 1⟧ ::= 0 ;;
               "mem"⟦V "$a" + 2⟧ ::= 0 ;;
               "mem"⟦V "$a" + 3⟧ ::= 0 ;;
               "mem"⟦V "$a" + 4⟧ ::= 0 ;;
               "mem"⟦V "$a" + 5⟧ ::= 0 ;;
               "mem"⟦V "$a" + 6⟧ ::= 0 ;;
               "mem"⟦V "$a" + 7⟧ ::= 0 ;;
               SKIP) ;;
              CALL "parse_rank" [G "h_rec" + 0, G "h_rec$b", G "h_rec$e", G "h_pl" + 0, G "h_pl$b", G "h_pl$e", G "h_len"] ;;
              G "h_kind" ::= 16)) (
            ("$a" ::= G "h_pre" + 12 ;;
             ASSERT (G "h_pre$b" <=? G "h_pre" + 12 &&? G "h_pre" + 12 + 1 <=? G "h_pre$e") ;;
             "t" ::= A "mem" (V "$a") + 256 * 0) ;;
            IF (V "t" ==? 3) (
              WHEN (G "h_len" ==? 4) (
                CALL "malloc" [24] ;;
                (G "h_rec" ::= G "ret_malloc" + 0 ;;
                 G "h_rec$b" ::= G "ret_malloc$b" ;;
                 G "h_rec$e" ::= G "ret_malloc$e") ;;
                CALL "parse_reset" [G "h_rec" + 0, G "h_rec$b", G "h_rec$e", G "h_pl" + 0, G "h_pl$b", G "h_pl$e"] ;;
                G "h_kind" ::= 3)) (
              ("$a" ::= G "h_pre" + 12 ;;
               ASSERT (G "h_pre$b" <=? G "h_pre" + 12 &&? G "h_pre" + 12 + 1 <=? G "h_pre$e") ;;
               "t" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "t" ==? 8) (
                WHEN (G "h_len" ==? 4) (
                  CALL "malloc" [24] ;;
                  (G "h_rec" ::= G "ret_malloc" + 0 ;;
                   G "h_rec$b" ::= G "ret_malloc$b" ;;
                   G "h_rec$e" ::= G "ret_malloc$e") ;;
                  CALL "parse_credit" [G "h_rec" + 0, G "h_rec$b", G "h_rec$e", G "h_pl" + 0, G "h_pl$b", G "h_pl$e"] ;;
                  G "h_kind" ::= 8))))))))

def parse_preludeBody : Cmd :=
  CALL "load_be32" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
  "a" ::= BV.lshr 32 (G "ret_load_be32") 8 ;;
  CALL "load_be32" [V "buf" + 5, V "buf$b", V "buf$e"] ;;
  "b" ::= BV.band 32 (G "ret_load_be32") 2147483647 ;;
  ("$a" ::= V "buf" + 3 ;;
   ASSERT (V "buf$b" <=? V "buf" + 3 &&? V "buf" + 3 + 1 <=? V "buf$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "buf" + 4 ;;
   ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 1 <=? V "buf$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "a" ;;
   "$a" ::= V "pre" + 0 ;;
   ASSERT (V "pre$b" <=? V "pre" + 0 &&? V "pre" + 0 + 8 <=? V "pre$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "b" ;;
   "$a" ::= V "pre" + 8 ;;
   ASSERT (V "pre$b" <=? V "pre" + 8 &&? V "pre" + 8 + 4 <=? V "pre$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "pre" + 12 ;;
   ASSERT (V "pre$b" <=? V "pre" + 12 &&? V "pre" + 12 + 1 <=? V "pre$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= V "f" ;;
   "$a" ::= V "pre" + 13 ;;
   ASSERT (V "pre$b" <=? V "pre" + 13 &&? V "pre" + 13 + 1 <=? V "pre$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "pre" + 14 ;;
  ASSERT (V "pre$b" <=? V "pre" + 14 &&? V "pre" + 14 + 1 <=? V "pre$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def parse_pairBody : Cmd :=
  CALL "load_be16" [V "pl" + 0, V "pl$b", V "pl$e"] ;;
  "id" ::= G "ret_load_be16" ;;
  CALL "load_be32" [V "pl" + 2, V "pl$b", V "pl$e"] ;;
  ("$v" ::= V "id" ;;
   "$a" ::= V "iv" + 0 ;;
   ASSERT (V "iv$b" <=? V "iv" + 0 &&? V "iv" + 0 + 4 <=? V "iv$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= G "ret_load_be32" ;;
  "$a" ::= V "iv" + 4 ;;
  ASSERT (V "iv$b" <=? V "iv" + 4 &&? V "iv" + 4 + 4 <=? V "iv$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def parse_pairsBody : Cmd :=
  ("$v" ::= BV.udiv 64 (V "pl_n") 6 ;;
   "$a" ::= V "n_out" + 0 ;;
   ASSERT (V "n_out$b" <=? V "n_out" + 0 &&? V "n_out" + 0 + 8 <=? V "n_out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "n_out" + 0 ;;
   ASSERT (V "n_out$b" <=? V "n_out" + 0 &&? V "n_out" + 0 + 8 <=? V "n_out$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "x" ==? 0) (
    ("none" ::= 0 ;;
     "none$b" ::= 0 ;;
     "none$e" ::= 0) ;;
    ("$v" ::= V "none" ;;
     "$a" ::= V "iv_out" + 0 ;;
     ASSERT (V "iv_out$b" <=? V "iv_out" + 0 &&? V "iv_out" + 0 + 8 <=? V "iv_out$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "none$b" ;;
     "mend"⟦V "$a"⟧ ::= V "none$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_parse_pairs" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "n_out" + 0 ;;
   ASSERT (V "n_out$b" <=? V "n_out" + 0 &&? V "n_out" + 0 + 8 <=? V "n_out$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "pool_alloc" [V "pool" + 0, V "pool$b", V "pool$e", BV.mul 64 (V "x") 8] ;;
  ("$v" ::= G "ret_pool_alloc" ;;
   "$a" ::= V "iv_out" + 0 ;;
   ASSERT (V "iv_out$b" <=? V "iv_out" + 0 &&? V "iv_out" + 0 + 8 <=? V "iv_out$e") ;;
   "mbase"⟦V "$a"⟧ ::= G "ret_pool_alloc$b" ;;
   "mend"⟦V "$a"⟧ ::= G "ret_pool_alloc$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "iv_out" + 0 ;;
   ASSERT (V "iv_out$b" <=? V "iv_out" + 0 &&? V "iv_out" + 0 + 8 <=? V "iv_out$e") ;;
   "t" ::= A "mem" (V "$a") ;;
   "t$b" ::= A "mbase" (V "$a") ;;
   "t$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "t" ==? 0) (
    G "ret_parse_pairs" ::= -901 ;;
    RET) ;;
  "i" ::= 0 ;;
  ("$a" ::= V "n_out" + 0 ;;
   ASSERT (V "n_out$b" <=? V "n_out" + 0 &&? V "n_out" + 0 + 8 <=? V "n_out$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHILE (V "i" <? V "x") (
    ("$a" ::= V "iv_out" + 0 ;;
     ASSERT (V "iv_out$b" <=? V "iv_out" + 0 &&? V "iv_out" + 0 + 8 <=? V "iv_out$e") ;;
     "t" ::= A "mem" (V "$a") ;;
     "t$b" ::= A "mbase" (V "$a") ;;
     "t$e" ::= A "mend" (V "$a")) ;;
    CALL "parse_pair" [V "t" + 8 * V "i", V "t$b", V "t$e", V "pl" + 6 * V "i", V "pl$b", V "pl$e"] ;;
    "i" ::= V "i" + 1 ;;
    "$a" ::= V "n_out" + 0 ;;
    ASSERT (V "n_out$b" <=? V "n_out" + 0 &&? V "n_out" + 0 + 8 <=? V "n_out$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  G "ret_parse_pairs" ::= 0 ;;
  RET

def parse_finalBody : Cmd :=
  CALL "load_be32" [V "pl" + 0, V "pl$b", V "pl$e"] ;;
  ("$v" ::= BV.band 32 (G "ret_load_be32") 2147483647 ;;
   "$a" ::= V "frame" + 16 ;;
   ASSERT (V "frame$b" <=? V "frame" + 16 &&? V "frame" + 16 + 4 <=? V "frame$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  CALL "load_be32" [V "pl" + 4, V "pl$b", V "pl$e"] ;;
  ("$v" ::= G "ret_load_be32" ;;
   "$a" ::= V "frame" + 20 ;;
   ASSERT (V "frame$b" <=? V "frame" + 20 &&? V "frame" + 20 + 4 <=? V "frame$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "data" ;;
   "$a" ::= V "frame" + 24 ;;
   ASSERT (V "frame$b" <=? V "frame" + 24 &&? V "frame" + 24 + 8 <=? V "frame$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "data$b" ;;
   "mend"⟦V "$a"⟧ ::= V "data$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  "$v" ::= V "data_n" ;;
  "$a" ::= V "frame" + 32 ;;
  ASSERT (V "frame$b" <=? V "frame" + 32 &&? V "frame" + 32 + 8 <=? V "frame$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def parse_final2Body : Cmd :=
  IF (V "pl_n" >? 8) ("dlen" ::= V "pl_n" - 8) ("dlen" ::= 0) ;;
  IF (V "dlen" ==? 0) (
    "data" ::= 0 ;;
    "data$b" ::= 0 ;;
    "data$e" ::= 0) (
    CALL "pool_alloc" [V "pool" + 0, V "pool$b", V "pool$e", V "dlen"] ;;
    ("data" ::= G "ret_pool_alloc" + 0 ;;
     "data$b" ::= G "ret_pool_alloc$b" ;;
     "data$e" ::= G "ret_pool_alloc$e") ;;
    WHEN (V "data" ==? 0) (
      G "ret_parse_final2" ::= -901 ;;
      RET) ;;
    CALL "memcpy" [V "data" + 0, V "data$b", V "data$e", V "pl" + 8, V "pl$b", V "pl$e", V "dlen"]) ;;
  CALL "parse_final" [V "frame" + 0, V "frame$b", V "frame$e", V "pl" + 0, V "pl$b", V "pl$e", V "data" + 0, V "data$b", V "data$e", V "dlen"] ;;
  G "ret_parse_final2" ::= 0 ;;
  RET

def parse_altBody : Cmd :=
  ("$a" ::= V "frame" + 16 ;;
   ASSERT (V "frame$b" <=? V "frame" + 16 &&? V "frame" + 16 + 8 <=? V "frame$e") ;;
   "body" ::= A "mem" (V "$a") ;;
   "body$b" ::= A "mbase" (V "$a") ;;
   "body$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "pl_n" ==? 0) (
    ("none" ::= 0 ;;
     "none$b" ::= 0 ;;
     "none$e" ::= 0) ;;
    ("$v" ::= V "none" ;;
     "$a" ::= V "body" + 0 ;;
     ASSERT (V "body$b" <=? V "body" + 0 &&? V "body" + 0 + 8 <=? V "body$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "none$b" ;;
     "mend"⟦V "$a"⟧ ::= V "none$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "body" + 8 ;;
     ASSERT (V "body$b" <=? V "body" + 8 &&? V "body" + 8 + 8 <=? V "body$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= V "none" ;;
     "$a" ::= V "body" + 16 ;;
     ASSERT (V "body$b" <=? V "body" + 16 &&? V "body" + 16 + 8 <=? V "body$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "none$b" ;;
     "mend"⟦V "$a"⟧ ::= V "none$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "body" + 24 ;;
     ASSERT (V "body$b" <=? V "body" + 24 &&? V "body" + 24 + 8 <=? V "body$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    RET) ;;
  ("p" ::= V "pl" + 0 ;;
   "p$b" ::= V "pl$b" ;;
   "p$e" ::= V "pl$e") ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "body" + 0 ;;
   ASSERT (V "body$b" <=? V "body" + 0 &&? V "body" + 0 + 8 <=? V "body$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "p$b" ;;
   "mend"⟦V "$a"⟧ ::= V "p$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("p" ::= V "p" + V "a_n" ;;
   "p$b" ::= V "p$b" ;;
   "p$e" ::= V "p$e") ;;
  ("$v" ::= V "a_n" ;;
   "$a" ::= V "body" + 8 ;;
   ASSERT (V "body$b" <=? V "body" + 8 &&? V "body" + 8 + 8 <=? V "body$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "body" + 16 ;;
   ASSERT (V "body$b" <=? V "body" + 16 &&? V "body" + 16 + 8 <=? V "body$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "p$b" ;;
   "mend"⟦V "$a"⟧ ::= V "p$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  "$v" ::= BV.cast 64 (V "pl" + V "pl_n" - V "p") ;;
  "$a" ::= V "body" + 24 ;;
  ASSERT (V "body$b" <=? V "body" + 24 &&? V "body" + 24 + 8 <=? V "body$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def parse_alt2Body : Cmd :=
  WHEN (V "pl_n" <? 2) (
    G "ret_parse_alt2" ::= 6 ;;
    RET) ;;
  CALL "load_be16" [V "pl" + 0, V "pl$b", V "pl$e"] ;;
  "a_n" ::= G "ret_load_be16" ;;
  CALL "pool_alloc" [V "pool" + 0, V "pool$b", V "pool$e", V "pl_n" - 2] ;;
  ("buf" ::= G "ret_pool_alloc" + 0 ;;
   "buf$b" ::= G "ret_pool_alloc$b" ;;
   "buf$e" ::= G "ret_pool_alloc$e") ;;
  WHEN (V "buf" ==? 0) (
    G "ret_parse_alt2" ::= -901 ;;
    RET) ;;
  CALL "copy_on" [V "buf" + 0, V "buf$b", V "buf$e", V "pl" + 2, V "pl$b", V "pl$e", V "pl_n" - 2] ;;
  CALL "parse_alt" [V "frame" + 0, V "frame$b", V "frame$e", V "a_n", V "buf" + 0, V "buf$b", V "buf$e", V "pl_n" - 2] ;;
  G "ret_parse_alt2" ::= 0 ;;
  RET

def parse_rankBody : Cmd :=
  WHEN (V "pl_n" <? 4) STOP ;;
  ("$a" ::= V "frame" + 16 ;;
   ASSERT (V "frame$b" <=? V "frame" + 16 &&? V "frame" + 16 + 8 <=? V "frame$e") ;;
   "body" ::= A "mem" (V "$a") ;;
   "body$b" ::= A "mbase" (V "$a") ;;
   "body$e" ::= A "mend" (V "$a")) ;;
  CALL "load_be32" [V "pl" + 0, V "pl$b", V "pl$e"] ;;
  ("$v" ::= BV.band 32 (G "ret_load_be32") 2147483647 ;;
   "$a" ::= V "body" + 0 ;;
   ASSERT (V "body$b" <=? V "body" + 0 &&? V "body" + 0 + 4 <=? V "body$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  IF (V "pl_n" >? 4) (
    ("v" ::= V "pl" + 4 ;;
     "v$b" ::= V "pl$b" ;;
     "v$e" ::= V "pl$e") ;;
    ("$v" ::= V "v" ;;
     "$a" ::= V "body" + 8 ;;
     ASSERT (V "body$b" <=? V "body" + 8 &&? V "body" + 8 + 8 <=? V "body$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "v$b" ;;
     "mend"⟦V "$a"⟧ ::= V "v$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= V "pl_n" - 4 ;;
    "$a" ::= V "body" + 16 ;;
    ASSERT (V "body$b" <=? V "body" + 16 &&? V "body" + 16 + 8 <=? V "body$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) (
    ("none" ::= 0 ;;
     "none$b" ::= 0 ;;
     "none$e" ::= 0) ;;
    ("$v" ::= V "none" ;;
     "$a" ::= V "body" + 8 ;;
     ASSERT (V "body$b" <=? V "body" + 8 &&? V "body" + 8 + 8 <=? V "body$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "none$b" ;;
     "mend"⟦V "$a"⟧ ::= V "none$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= 0 ;;
    "$a" ::= V "body" + 16 ;;
    ASSERT (V "body$b" <=? V "body" + 16 &&? V "body" + 16 + 8 <=? V "body$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP)

def parse_resetBody : Cmd :=
  CALL "load_be32" [V "pl" + 0, V "pl$b", V "pl$e"] ;;
  "$v" ::= G "ret_load_be32" ;;
  "$a" ::= V "frame" + 16 ;;
  ASSERT (V "frame$b" <=? V "frame" + 16 &&? V "frame" + 16 + 4 <=? V "frame$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def parse_creditBody : Cmd :=
  CALL "load_be32" [V "pl" + 0, V "pl$b", V "pl$e"] ;;
  "$v" ::= BV.band 32 (G "ret_load_be32") 2147483647 ;;
  "$a" ::= V "frame" + 16 ;;
  ASSERT (V "frame$b" <=? V "frame" + 16 &&? V "frame" + 16 + 4 <=? V "frame$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def load_be16Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [2] ;;
   ("np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "np" + 0, V "np$b", V "np$e", V "data" + 0, V "data$b", V "data$e", 2] ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 2 <=? V "np$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   G "ret_load_be16" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "x") 255) 8) (BV.lshr 16 (V "x") 8) ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def load_be32Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "np" + 0, V "np$b", V "np$e", V "data" + 0, V "data$b", V "data$e", 4] ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 4 <=? V "np$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   G "ret_load_be32" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 255) 24) (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "x") 8) 255) 16)) (BV.bor 32 (BV.shl 32 (BV.band 32 (BV.lshr 32 (V "x") 16) 255) 8) (BV.lshr 32 (V "x") 24)) ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def copy_onBody : Cmd :=
  WHEN (V "len" ==? 0) (
    (G "ret_copy_on" ::= V "dest" + 0 ;;
     G "ret_copy_on$b" ::= V "dest$b" ;;
     G "ret_copy_on$e" ::= V "dest$e") ;;
    RET) ;;
  CALL "memcpy" [V "dest" + 0, V "dest$b", V "dest$e", V "src" + 0, V "src$b", V "src$e", V "len"] ;;
  (G "ret_copy_on" ::= V "dest" + V "len" ;;
   G "ret_copy_on$b" ::= V "dest$b" ;;
   G "ret_copy_on$e" ::= V "dest$e") ;;
  RET

def sys_allocBody : Cmd :=
  CALL "malloc" [V "size"] ;;
  (G "ret_sys_alloc" ::= G "ret_malloc" + 0 ;;
   G "ret_sys_alloc$b" ::= G "ret_malloc$b" ;;
   G "ret_sys_alloc$e" ::= G "ret_malloc$e") ;;
  RET

def pool_allocBody : Cmd :=
  ("$a" ::= V "pool" + 8 ;;
   ASSERT (V "pool$b" <=? V "pool" + 8 &&? V "pool" + 8 + 8 <=? V "pool$e") ;;
   "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "pool" + 0 ;;
   ASSERT (V "pool$b" <=? V "pool" + 0 &&? V "pool" + 0 + 8 <=? V "pool$e") ;;
   "aux" ::= A "mem" (V "$a") ;;
   "aux$b" ::= A "mbase" (V "$a") ;;
   "aux$e" ::= A "mend" (V "$a")) ;;
  IF (V "f" ==? 1) (
    CALL "sys_alloc" [V "size", V "aux" + 0, V "aux$b", V "aux$e"] ;;
    (G "ret_pool_alloc" ::= G "ret_sys_alloc" + 0 ;;
     G "ret_pool_alloc$b" ::= G "ret_sys_alloc$b" ;;
     G "ret_pool_alloc$e" ::= G "ret_sys_alloc$e") ;;
    RET) (
    STOP)

def pool_defaultBody : Cmd :=
  (G "ret_pool_default" ::= G "g_pool" + 0 ;;
   G "ret_pool_default$b" ::= G "g_pool$b" ;;
   G "ret_pool_default$e" ::= G "g_pool$e") ;;
  RET

/-- Unpackers of the records of a framed binary protocol. A frame starts with a
9-byte prelude: a 24-bit big-endian pl length, a type byte, a flags
byte, a 31-bit stream number (the top bit masked). The prelude record is 16
bytes: length (64-bit) at 0, stream number (32-bit) at 8, type at 12, flags
at 13, a reserved byte at 14. The harness unpacks the prelude from the first
9 input bytes, then the rest of the input as the pl of its type, with
the length checks a receiver makes before each call: a list of 6-byte
(16-bit id, 32-bit value) pairs into an allocated array of 8-byte records
(type 4, length a multiple of 6); a final record of two 32-bit words and
trailing bytes copied out (type 7, length at least 8); a 16-bit length, then
two byte strings, the pl copied out (type 10); a 31-bit stream number
then a byte string left in place (type 16, length at least 4); one 32-bit
word (types 3 and 8, length 4). Allocation goes through the default
allocator of the library code. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_load_be16" : GVar), ("ret_load_be32" : GVar), ("ret_copy_on" : GVar), ("ret_copy_on$b" : GVar), ("ret_copy_on$e" : GVar), ("ret_sys_alloc" : GVar), ("ret_sys_alloc$b" : GVar), ("ret_sys_alloc$e" : GVar), ("ret_pool_alloc" : GVar), ("ret_pool_alloc$b" : GVar), ("ret_pool_alloc$e" : GVar), ("ret_pool_default" : GVar), ("ret_pool_default$b" : GVar), ("ret_pool_default$e" : GVar), ("g_pool" : GVar), ("g_pool$b" : GVar), ("g_pool$e" : GVar), ("ret_parse_pairs" : GVar), ("ret_parse_final2" : GVar), ("ret_parse_alt2" : GVar), ("h_kind" : GVar), ("h_short" : GVar), ("h_len" : GVar), ("h_rv" : GVar), ("h_pool" : GVar), ("h_pool$b" : GVar), ("h_pool$e" : GVar), ("h_pre" : GVar), ("h_pre$b" : GVar), ("h_pre$e" : GVar), ("h_pl" : GVar), ("h_pl$b" : GVar), ("h_pl$e" : GVar), ("h_iv" : GVar), ("h_iv$b" : GVar), ("h_iv$e" : GVar), ("h_niv" : GVar), ("h_niv$b" : GVar), ("h_niv$e" : GVar), ("h_rec" : GVar), ("h_rec$b" : GVar), ("h_rec$e" : GVar), ("h_body" : GVar), ("h_body$b" : GVar), ("h_body$e" : GVar)]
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
    (("main", proc [] ["t", "$a", "$v"] mainBody) : PName × Proc),
    (("parse_prelude", proc ["pre", "pre$b", "pre$e", "buf", "buf$b", "buf$e"] ["a", "b", "t", "f", "$a", "$v"] parse_preludeBody) : PName × Proc),
    (("parse_pair", proc ["iv", "iv$b", "iv$e", "pl", "pl$b", "pl$e"] ["id", "$a", "$v"] parse_pairBody) : PName × Proc),
    (("parse_pairs", proc ["iv_out", "iv_out$b", "iv_out$e", "n_out", "n_out$b", "n_out$e", "pl", "pl$b", "pl$e", "pl_n", "pool", "pool$b", "pool$e"] ["t", "t$b", "t$e", "none", "none$b", "none$e", "x", "i", "$a", "$v"] parse_pairsBody) : PName × Proc),
    (("parse_final", proc ["frame", "frame$b", "frame$e", "pl", "pl$b", "pl$e", "data", "data$b", "data$e", "data_n"] ["$a", "$v"] parse_finalBody) : PName × Proc),
    (("parse_final2", proc ["frame", "frame$b", "frame$e", "pl", "pl$b", "pl$e", "pl_n", "pool", "pool$b", "pool$e"] ["data", "data$b", "data$e", "dlen", "$a", "$v"] parse_final2Body) : PName × Proc),
    (("parse_alt", proc ["frame", "frame$b", "frame$e", "a_n", "pl", "pl$b", "pl$e", "pl_n"] ["body", "body$b", "body$e", "p", "p$b", "p$e", "none", "none$b", "none$e", "$a", "$v"] parse_altBody) : PName × Proc),
    (("parse_alt2", proc ["frame", "frame$b", "frame$e", "pl", "pl$b", "pl$e", "pl_n", "pool", "pool$b", "pool$e"] ["buf", "buf$b", "buf$e", "a_n", "$a", "$v"] parse_alt2Body) : PName × Proc),
    (("parse_rank", proc ["frame", "frame$b", "frame$e", "pl", "pl$b", "pl$e", "pl_n"] ["body", "body$b", "body$e", "v", "v$b", "v$e", "none", "none$b", "none$e", "$a", "$v"] parse_rankBody) : PName × Proc),
    (("parse_reset", proc ["frame", "frame$b", "frame$e", "pl", "pl$b", "pl$e"] ["$a", "$v"] parse_resetBody) : PName × Proc),
    (("parse_credit", proc ["frame", "frame$b", "frame$e", "pl", "pl$b", "pl$e"] ["$a", "$v"] parse_creditBody) : PName × Proc),
    (("load_be16", proc ["data", "data$b", "data$e"] ["np", "np$b", "np$e", "x", "$a", "$v", "$sp"] load_be16Body) : PName × Proc),
    (("load_be32", proc ["data", "data$b", "data$e"] ["np", "np$b", "np$e", "x", "$a", "$v", "$sp"] load_be32Body) : PName × Proc),
    (("copy_on", proc ["dest", "dest$b", "dest$e", "src", "src$b", "src$e", "len"] ["$a", "$v"] copy_onBody) : PName × Proc),
    (("sys_alloc", proc ["size", "aux", "aux$b", "aux$e"] ["$a", "$v"] sys_allocBody) : PName × Proc),
    (("pool_alloc", proc ["pool", "pool$b", "pool$e", "size"] ["aux", "aux$b", "aux$e", "f", "$a", "$v"] pool_allocBody) : PName × Proc),
    (("pool_default", proc [] ["$a", "$v"] pool_defaultBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T205
