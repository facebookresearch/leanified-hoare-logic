/-
  memsafe benchmark `memsafe_650`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T650Wf.lean`.

  SPDX-License-Identifier: Apache-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T650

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
   (CALL "malloc" [1024] ;;
    (G "h_log" ::= G "ret_malloc" + 0 ;;
     G "h_log$b" ::= G "ret_malloc$b" ;;
     G "h_log$e" ::= G "ret_malloc$e") ;;
    G "h_nl" ::= 0) ;;
   IF (G "$n" ==? 0) (
     G "h_stage" ::= 0) (
     G "h_stage" ::= 1 ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      G "h_cap" ::= A "mem" (V "$a") + 256 * 0) ;;
     (CALL "malloc" [G "h_cap"] ;;
      G "h_buf" ::= G "ret_malloc" + 0 ;;
      G "h_buf$b" ::= G "ret_malloc$b" ;;
      G "h_buf$e" ::= G "ret_malloc$e") ;;
     (CALL "malloc" [16] ;;
      G "h_c" ::= G "ret_malloc" + 0 ;;
      G "h_c$b" ::= G "ret_malloc$b" ;;
      G "h_c$e" ::= G "ret_malloc$e") ;;
     (G "h_p" ::= G "$in" + 1 ;;
      G "h_p$b" ::= G "$in$b" ;;
      G "h_p$e" ::= G "$in$e") ;;
     (("$v" ::= G "h_p" ;;
       "$a" ::= G "h_c" + 0 ;;
       ASSERT (G "h_c$b" <=? G "h_c" + 0 &&? G "h_c" + 0 + 8 <=? G "h_c$e") ;;
       "mbase"⟦V "$a"⟧ ::= G "h_p$b" ;;
       "mend"⟦V "$a"⟧ ::= G "h_p$e" ;;
       "mem"⟦V "$a"⟧ ::= V "$v" ;;
       "mem"⟦V "$a" + 1⟧ ::= 0 ;;
       "mem"⟦V "$a" + 2⟧ ::= 0 ;;
       "mem"⟦V "$a" + 3⟧ ::= 0 ;;
       "mem"⟦V "$a" + 4⟧ ::= 0 ;;
       "mem"⟦V "$a" + 5⟧ ::= 0 ;;
       "mem"⟦V "$a" + 6⟧ ::= 0 ;;
       "mem"⟦V "$a" + 7⟧ ::= 0 ;;
       SKIP) ;;
      "$v" ::= G "$n" - 1 ;;
      "$a" ::= G "h_c" + 8 ;;
      ASSERT (G "h_c$b" <=? G "h_c" + 8 &&? G "h_c" + 8 + 8 <=? G "h_c$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     (CALL "malloc" [48] ;;
      G "h_root" ::= G "ret_malloc" + 0 ;;
      G "h_root$b" ::= G "ret_malloc$b" ;;
      G "h_root$e" ::= G "ret_malloc$e") ;;
     (CALL "malloc" [384] ;;
      G "h_kids" ::= G "ret_malloc" + 0 ;;
      G "h_kids$b" ::= G "ret_malloc$b" ;;
      G "h_kids$e" ::= G "ret_malloc$e") ;;
     CALL "open_given" [G "h_root" + 0, G "h_root$b", G "h_root$e", G "h_buf" + 0, G "h_buf$b", G "h_buf$e", G "h_cap"] ;;
     ("cur" ::= G "h_root" + 0 ;;
      "cur$b" ::= G "h_root$b" ;;
      "cur$e" ::= G "h_root$e") ;;
     "depth" ::= 0 ;;
     (CALL "alloca" [1] ;;
      "op" ::= G "ret_alloca" + 0 ;;
      "op$b" ::= G "ret_alloca$b" ;;
      "op$e" ::= G "ret_alloca$e") ;;
     (CALL "alloca" [1] ;;
      "ap" ::= G "ret_alloca" + 0 ;;
      "ap$b" ::= G "ret_alloca$b" ;;
      "ap$e" ::= G "ret_alloca$e") ;;
     (CALL "alloca" [1] ;;
      "b1p" ::= G "ret_alloca" + 0 ;;
      "b1p$b" ::= G "ret_alloca$b" ;;
      "b1p$e" ::= G "ret_alloca$e") ;;
     (CALL "alloca" [1] ;;
      "b2p" ::= G "ret_alloca" + 0 ;;
      "b2p$b" ::= G "ret_alloca$b" ;;
      "b2p$e" ::= G "ret_alloca$e") ;;
     "k" ::= 0 ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1 &&? V "k" <? 32) (
       CALL "take_u8" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "op" + 0, V "op$b", V "op$e"] ;;
       IF (G "ret_take_u8" ==? 0) (
         "go" ::= 0) (
         ("$a" ::= V "op" + 0 ;;
          ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 1 <=? V "op$e") ;;
          "o" ::= A "mem" (V "$a") + 256 * 0) ;;
         "r" ::= 1 ;;
         "x" ::= V "o" % 8 ;;
         IF (V "x" ==? 0) (
           (("$v" ::= 0 ;;
             "$a" ::= V "ap" + 0 ;;
             ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 1 <=? V "ap$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            CALL "take_u8" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "ap" + 0, V "ap$b", V "ap$e"] ;;
            "$a" ::= V "ap" + 0 ;;
            ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 1 <=? V "ap$e") ;;
            "a" ::= A "mem" (V "$a") + 256 * 0) ;;
           "num" ::= V "a" % 32 ;;
           WHEN (V "num" ==? 31) (
             (("$v" ::= 0 ;;
               "$a" ::= V "b2p" + 0 ;;
               ASSERT (V "b2p$b" <=? V "b2p" + 0 &&? V "b2p" + 0 + 1 <=? V "b2p$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              CALL "take_u8" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "b2p" + 0, V "b2p$b", V "b2p$e"] ;;
              "$a" ::= V "b2p" + 0 ;;
              ASSERT (V "b2p$b" <=? V "b2p" + 0 &&? V "b2p" + 0 + 1 <=? V "b2p$e") ;;
              "b2" ::= A "mem" (V "$a") + 256 * 0) ;;
             "num" ::= 31 + V "b2") ;;
           "t" ::= BV.bor 32 (BV.shl 32 (BV.band 32 (V "a") 224) 24) (V "num") ;;
           WHEN (V "depth" <? 8) (
             CALL "add_tagged" [V "cur" + 0, V "cur$b", V "cur$e", G "h_kids" + 48 * V "depth", G "h_kids$b", G "h_kids$e", V "t"] ;;
             "r" ::= G "ret_add_tagged" ;;
             WHEN (V "r" !=? 0) (
               ("cur" ::= G "h_kids" + 48 * V "depth" ;;
                "cur$b" ::= G "h_kids$b" ;;
                "cur$e" ::= G "h_kids$e") ;;
               "depth" ::= V "depth" + 1))) (
           IF (V "x" ==? 1) (
             (("$v" ::= 0 ;;
               "$a" ::= V "b1p" + 0 ;;
               ASSERT (V "b1p$b" <=? V "b1p" + 0 &&? V "b1p" + 0 + 1 <=? V "b1p$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              CALL "take_u8" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "b1p" + 0, V "b1p$b", V "b1p$e"] ;;
              "$a" ::= V "b1p" + 0 ;;
              ASSERT (V "b1p$b" <=? V "b1p" + 0 &&? V "b1p" + 0 + 1 <=? V "b1p$e") ;;
              "b1" ::= A "mem" (V "$a") + 256 * 0) ;;
             (("$v" ::= 0 ;;
               "$a" ::= V "b2p" + 0 ;;
               ASSERT (V "b2p$b" <=? V "b2p" + 0 &&? V "b2p" + 0 + 1 <=? V "b2p$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              CALL "take_u8" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "b2p" + 0, V "b2p$b", V "b2p$e"] ;;
              "$a" ::= V "b2p" + 0 ;;
              ASSERT (V "b2p$b" <=? V "b2p" + 0 &&? V "b2p" + 0 + 1 <=? V "b2p$e") ;;
              "b2" ::= A "mem" (V "$a") + 256 * 0) ;;
             "v" ::= BV.bor 64 (BV.shl 64 (V "b1") (8 * (V "o" / 8 % 8))) (V "b2") ;;
             CALL "add_uint" [V "cur" + 0, V "cur$b", V "cur$e", V "v"] ;;
             "r" ::= G "ret_add_uint") (
             IF (V "x" ==? 2) (
               (("$v" ::= 0 ;;
                 "$a" ::= V "b1p" + 0 ;;
                 ASSERT (V "b1p$b" <=? V "b1p" + 0 &&? V "b1p" + 0 + 1 <=? V "b1p$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) ;;
                CALL "take_u8" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "b1p" + 0, V "b1p$b", V "b1p$e"] ;;
                "$a" ::= V "b1p" + 0 ;;
                ASSERT (V "b1p$b" <=? V "b1p" + 0 &&? V "b1p" + 0 + 1 <=? V "b1p$e") ;;
                "b1" ::= A "mem" (V "$a") + 256 * 0) ;;
               (("$v" ::= 0 ;;
                 "$a" ::= V "b2p" + 0 ;;
                 ASSERT (V "b2p$b" <=? V "b2p" + 0 &&? V "b2p" + 0 + 1 <=? V "b2p$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) ;;
                CALL "take_u8" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "b2p" + 0, V "b2p$b", V "b2p$e"] ;;
                "$a" ::= V "b2p" + 0 ;;
                ASSERT (V "b2p$b" <=? V "b2p" + 0 &&? V "b2p" + 0 + 1 <=? V "b2p$e") ;;
                "b2" ::= A "mem" (V "$a") + 256 * 0) ;;
               "v" ::= BV.bor 64 (BV.shl 64 (V "b1") (8 * (V "o" / 8 % 8))) (V "b2") ;;
               WHEN (V "v" >=? 9223372036854775808) ("v" ::= V "v" - 18446744073709551616) ;;
               CALL "add_int" [V "cur" + 0, V "cur$b", V "cur$e", V "v"] ;;
               "r" ::= G "ret_add_int") (
               IF (V "x" ==? 3) (
                 CALL "add_flag" [V "cur" + 0, V "cur$b", V "cur$e", V "o" / 8 % 2 * 8] ;;
                 "r" ::= G "ret_add_flag") (
                 IF (V "x" ==? 4) (
                   "m" ::= V "o" / 8 ;;
                   ("$a" ::= G "h_c" + 8 ;;
                    ASSERT (G "h_c$b" <=? G "h_c" + 8 &&? G "h_c" + 8 + 8 <=? G "h_c$e") ;;
                    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                   WHEN (V "x" <? V "m") (
                     "$a" ::= G "h_c" + 8 ;;
                     ASSERT (G "h_c$b" <=? G "h_c" + 8 &&? G "h_c" + 8 + 8 <=? G "h_c$e") ;;
                     "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                   ("$a" ::= G "h_c" + 0 ;;
                    ASSERT (G "h_c$b" <=? G "h_c" + 0 &&? G "h_c" + 0 + 8 <=? G "h_c$e") ;;
                    "d" ::= A "mem" (V "$a") ;;
                    "d$b" ::= A "mbase" (V "$a") ;;
                    "d$e" ::= A "mend" (V "$a")) ;;
                   CALL "add_octets" [V "cur" + 0, V "cur$b", V "cur$e", V "d" + 0, V "d$b", V "d$e", V "m"] ;;
                   "r" ::= G "ret_add_octets" ;;
                   CALL "skip_n" [G "h_c" + 0, G "h_c$b", G "h_c$e", V "m"]) (
                   IF (V "x" ==? 5) (
                     CALL "add_zeros" [V "cur" + 0, V "cur$b", V "cur$e", V "o" / 8 * 8] ;;
                     "r" ::= G "ret_add_zeros") (
                     IF (V "x" ==? 6) (
                       WHEN (V "depth" >? 0) (
                         "depth" ::= V "depth" - 1 ;;
                         IF (V "depth" !=? 0) (
                           "cur" ::= G "h_kids" + 48 * (V "depth" - 1) ;;
                           "cur$b" ::= G "h_kids$b" ;;
                           "cur$e" ::= G "h_kids$e") (
                           "cur" ::= G "h_root" + 0 ;;
                           "cur$b" ::= G "h_root$b" ;;
                           "cur$e" ::= G "h_root$e"))) (
                       CALL "flush_b" [V "cur" + 0, V "cur$b", V "cur$e"] ;;
                       "r" ::= G "ret_flush_b"))))))) ;;
         WHEN (G "h_nl" <? 128) (
           ("$v" ::= BV.cast 64 (V "r") ;;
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
         WHEN (V "r" ==? 0) ("go" ::= 0) ;;
         "k" ::= V "k" + 1)) ;;
     (CALL "alloca" [8] ;;
      G "h_lenp" ::= G "ret_alloca" + 0 ;;
      G "h_lenp$b" ::= G "ret_alloca$b" ;;
      G "h_lenp$e" ::= G "ret_alloca$e") ;;
     CALL "finish_b" [G "h_root" + 0, G "h_root$b", G "h_root$e", 0, 0, 0, G "h_lenp" + 0, G "h_lenp$b", G "h_lenp$e"] ;;
     G "h_f" ::= G "ret_finish_b")) ;;
  G "stk_top" ::= V "$sp"

def open_givenBody : Cmd :=
  CALL "zero_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  CALL "start_b" [V "b" + 0, V "b$b", V "b$e", V "buf" + 0, V "buf$b", V "buf$e", V "len", 0] ;;
  G "ret_open_given" ::= 1 ;;
  RET

def take_u8Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "take_n" [V "s" + 0, V "s$b", V "s$e", V "pp" + 0, V "pp$b", V "pp$e", 1] ;;
   WHEN (G "ret_take_n" ==? 0) (
     G "ret_take_u8" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "d" + 0 ;;
    ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$v" ::= V "c" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "ret_take_u8" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_taggedBody : Cmd :=
  CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  WHEN (G "ret_flush_b" ==? 0) (
    G "ret_add_tagged" ::= 0 ;;
    RET) ;;
  "tb" ::= BV.band 8 (BV.lshr 32 (V "t") 24) 224 ;;
  "num" ::= BV.band 32 (V "t") 536870911 ;;
  IF (V "num" >=? 31) (
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 8 (V "tb") 31] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_tagged" ::= 0 ;;
      RET) ;;
    CALL "add_b128" [V "b" + 0, V "b$b", V "b$e", V "num"] ;;
    WHEN (G "ret_add_b128" ==? 0) (
      G "ret_add_tagged" ::= 0 ;;
      RET)) (
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 (V "tb") (V "num")] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_tagged" ::= 0 ;;
      RET)) ;;
  CALL "add_sub" [V "b" + 0, V "b$b", V "b$e", V "oc" + 0, V "oc$b", V "oc$e", 1, 1] ;;
  G "ret_add_tagged" ::= G "ret_add_sub" ;;
  RET

def add_uintBody : Cmd :=
  CALL "add_uint_tag" [V "b" + 0, V "b$b", V "b$e", V "v", 2] ;;
  G "ret_add_uint" ::= G "ret_add_uint_tag" ;;
  RET

def add_intBody : Cmd :=
  CALL "add_int_tag" [V "b" + 0, V "b$b", V "b$e", V "v", 2] ;;
  G "ret_add_int" ::= G "ret_add_int_tag" ;;
  RET

def add_flagBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [48] ;;
    "ch" ::= G "ret_alloca" + 0 ;;
    "ch$b" ::= G "ret_alloca$b" ;;
    "ch$e" ::= G "ret_alloca$e") ;;
   CALL "add_tagged" [V "b" + 0, V "b$b", V "b$e", V "ch" + 0, V "ch$b", V "ch$e", 1] ;;
   WHEN (G "ret_add_tagged" ==? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_flag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   IF (V "v" !=? 0) (
     CALL "add_u8" [V "ch" + 0, V "ch$b", V "ch$e", 255]) (
     CALL "add_u8" [V "ch" + 0, V "ch$b", V "ch$e", 0]) ;;
   WHEN (G "ret_add_u8" ==? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_flag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
   WHEN (G "ret_flush_b" ==? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_flag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   G "ret_add_flag" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_octetsBody : Cmd :=
  CALL "add_item" [V "b" + 0, V "b$b", V "b$e", 4, V "d" + 0, V "d$b", V "d$e", V "len"] ;;
  G "ret_add_octets" ::= G "ret_add_item" ;;
  RET

def skip_nBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "take_n" [V "s" + 0, V "s$b", V "s$e", V "pp" + 0, V "pp$b", V "pp$e", V "n"] ;;
   G "ret_skip_n" ::= G "ret_take_n" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_zerosBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "op" ::= G "ret_alloca" + 0 ;;
    "op$b" ::= G "ret_alloca$b" ;;
    "op$e" ::= G "ret_alloca$e") ;;
   CALL "add_space" [V "b" + 0, V "b$b", V "b$e", V "op" + 0, V "op$b", V "op$e", V "len"] ;;
   WHEN (G "ret_add_space" ==? 0) (
     G "ret_add_zeros" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "op" + 0 ;;
    ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 8 <=? V "op$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "len" !=? 0) (CALL "memset" [V "o" + 0, V "o$b", V "o$e", 0, V "len"]) ;;
   G "ret_add_zeros" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def flush_bBody : Cmd :=
  CALL "base_of" [V "b" + 0, V "b$b", V "b$e"] ;;
  ("s" ::= G "ret_base_of" + 0 ;;
   "s$b" ::= G "ret_base_of$b" ;;
   "s$e" ::= G "ret_base_of$e") ;;
  WHEN (V "s" ==? 0) (
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 24 ;;
   ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "x") 2 !=? 0) (
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "c" ::= A "mem" (V "$a") ;;
   "c$b" ::= A "mbase" (V "$a") ;;
   "c$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "c" ==? 0) (
    G "ret_flush_b" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "c" ::= A "mem" (V "$a") ;;
   "c$b" ::= A "mbase" (V "$a") ;;
   "c$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "c" + 8 ;;
   ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 1 <=? V "c$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ASSERT (V "x" !=? 0) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "k" ::= A "mem" (V "$a") ;;
   "k$b" ::= A "mbase" (V "$a") ;;
   "k$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "k" + 16 ;;
   ASSERT (V "k$b" <=? V "k" + 16 &&? V "k" + 16 + 8 <=? V "k$e") ;;
   "kb" ::= A "mem" (V "$a") ;;
   "kb$b" ::= A "mbase" (V "$a") ;;
   "kb$e" ::= A "mend" (V "$a")) ;;
  ASSERT (V "kb" ==? V "s") ;;
  ("$a" ::= V "k" + 24 ;;
   ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "k" + 32 ;;
   ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
   "p" ::= A "mem" (V "$a") + 256 * 0) ;;
  "start" ::= BV.add 64 (V "o") (V "p") ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "c" ::= A "mem" (V "$a") ;;
   "c$b" ::= A "mbase" (V "$a") ;;
   "c$e" ::= A "mend" (V "$a")) ;;
  CALL "flush_b" [V "c" + 0, V "c$b", V "c$e"] ;;
  WHEN (G "ret_flush_b" ==? 0) (
    CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "k" + 24 ;;
   ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "x" ::= 0 ;;
  IF (V "start" <? V "o") (
    "x" ::= 1) (
    ("$a" ::= V "s" + 8 ;;
     ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "l" <? V "start") ("x" ::= 1)) ;;
  WHEN (V "x" ==? 1) (
    CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "len" ::= BV.sub 64 (V "l") (V "start") ;;
  ("$a" ::= V "k" + 33 ;;
   ASSERT (V "k$b" <=? V "k" + 33 &&? V "k" + 33 + 1 <=? V "k$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "x") 1 !=? 0) (
    ("$a" ::= V "k" + 32 ;;
     ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
     "p" ::= A "mem" (V "$a") + 256 * 0) ;;
    ASSERT (V "p" ==? 1) ;;
    WHEN (V "len" >? 4294967294) (
      CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
      G "ret_flush_b" ::= 0 ;;
      RET) ;;
    IF (V "len" >? 16777215) (
      "ll" ::= 5 ;;
      "ilb" ::= 132) (
      IF (V "len" >? 65535) (
        "ll" ::= 4 ;;
        "ilb" ::= 131) (
        IF (V "len" >? 255) (
          "ll" ::= 3 ;;
          "ilb" ::= 130) (
          IF (V "len" >? 127) (
            "ll" ::= 2 ;;
            "ilb" ::= 129) (
            "ll" ::= 1 ;;
            "ilb" ::= BV.cast 8 (V "len") ;;
            "len" ::= 0)))) ;;
    WHEN (V "ll" !=? 1) (
      "eb" ::= BV.sub 64 (V "ll") 1 ;;
      CALL "add_b" [V "s" + 0, V "s$b", V "s$e", 0, 0, 0, V "eb"] ;;
      WHEN (G "ret_add_b" ==? 0) (
        CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
        G "ret_flush_b" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
       "buf" ::= A "mem" (V "$a") ;;
       "buf$b" ::= A "mbase" (V "$a") ;;
       "buf$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "len" !=? 0) (
        CALL "memmove" [V "buf" + BV.add 64 (V "start") (V "eb"), V "buf$b", V "buf$e", V "buf" + V "start", V "buf$b", V "buf$e", V "len"])) ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "k" + 24 ;;
     ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
     "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= BV.add 64 (V "o") 1 ;;
     "$a" ::= V "k" + 24 ;;
     ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= V "ilb" ;;
     "$a" ::= V "buf" + V "o" ;;
     ASSERT (V "buf$b" <=? V "buf" + V "o" &&? V "buf" + V "o" + 1 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "$v" ::= BV.sub 8 (V "ll") 1 ;;
    "$a" ::= V "k" + 32 ;;
    ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  ("$a" ::= V "k" + 32 ;;
   ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
   "p" ::= A "mem" (V "$a") + 256 * 0) ;;
  "i" ::= BV.sub 64 (V "p") 1 ;;
  ("$a" ::= V "k" + 32 ;;
   ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
   "p" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "i" <? V "p") (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "k" + 24 ;;
     ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
     "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= BV.cast 8 (V "len") ;;
     "$a" ::= V "buf" + BV.add 64 (V "o") (V "i") ;;
     ASSERT (V "buf$b" <=? V "buf" + BV.add 64 (V "o") (V "i") &&? V "buf" + BV.add 64 (V "o") (V "i") + 1 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "len" ::= BV.lshr 64 (V "len") 8 ;;
    "i" ::= BV.sub 64 (V "i") 1 ;;
    "$a" ::= V "k" + 32 ;;
    ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
    "p" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "len" !=? 0) (
    CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("kb" ::= 0 ;;
   "kb$b" ::= 0 ;;
   "kb$e" ::= 0) ;;
  ("$v" ::= V "kb" ;;
   "$a" ::= V "k" + 16 ;;
   ASSERT (V "k$b" <=? V "k" + 16 &&? V "k" + 16 + 8 <=? V "k$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "kb$b" ;;
   "mend"⟦V "$a"⟧ ::= V "kb$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "kb" ;;
   "$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "kb$b" ;;
   "mend"⟦V "$a"⟧ ::= V "kb$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  G "ret_flush_b" ::= 1 ;;
  RET

def finish_bBody : Cmd :=
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" !=? 0) (
    G "ret_finish_b" ::= 0 ;;
    RET) ;;
  CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  WHEN (G "ret_flush_b" ==? 0) (
    G "ret_finish_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "x") 1 !=? 0 &&? (V "od" ==? 0 ||? V "ol" ==? 0)) (
    G "ret_finish_b" ::= 0 ;;
    RET) ;;
  WHEN (V "od" !=? 0) (
    ("$a" ::= V "b" + (16 + 0) ;;
     ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    "$v" ::= V "buf" ;;
    "$a" ::= V "od" + 0 ;;
    ASSERT (V "od$b" <=? V "od" + 0 &&? V "od" + 0 + 8 <=? V "od$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "buf$b" ;;
    "mend"⟦V "$a"⟧ ::= V "buf$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
  WHEN (V "ol" !=? 0) (
    ("$a" ::= V "b" + (16 + 8) ;;
     ASSERT (V "b$b" <=? V "b" + (16 + 8) &&? V "b" + (16 + 8) + 8 <=? V "b$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "$v" ::= V "l" ;;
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
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  ("$v" ::= V "z" ;;
   "$a" ::= V "b" + (16 + 0) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
   "mend"⟦V "$a"⟧ ::= V "z$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  CALL "drop_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  G "ret_finish_b" ::= 1 ;;
  RET

def zero_bBody : Cmd :=
  WHEN (48 !=? 0) (CALL "memset" [V "b" + 0, V "b$b", V "b$e", 0, 48])

def start_bBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  ("$v" ::= V "z" ;;
   "$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
   "mend"⟦V "$a"⟧ ::= V "z$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "buf" ;;
   "$a" ::= V "b" + (16 + 0) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "buf$b" ;;
   "mend"⟦V "$a"⟧ ::= V "buf$e" ;;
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
   "$a" ::= V "b" + (16 + 8) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 8) &&? V "b" + (16 + 8) + 8 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "cap" ;;
   "$a" ::= V "b" + (16 + 16) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 16) &&? V "b" + (16 + 16) + 8 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.bor 8 (BV.band 8 (V "x") 254) (BV.band 8 (V "grow") 1) ;;
   "$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  "$v" ::= BV.band 8 (V "x") 253 ;;
  "$a" ::= V "b" + (16 + 24) ;;
  ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def take_nBody : Cmd :=
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "l" <? V "n") (
    G "ret_take_n" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "d" ;;
   "$a" ::= V "pp" + 0 ;;
   ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
   "mend"⟦V "$a"⟧ ::= V "d$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("d" ::= V "d" + V "n" ;;
   "d$b" ::= V "d$b" ;;
   "d$e" ::= V "d$e") ;;
  ("$v" ::= V "d" ;;
   "$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
   "mend"⟦V "$a"⟧ ::= V "d$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.sub 64 (V "l") (V "n") ;;
   "$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_take_n" ::= 1 ;;
  RET

def add_u8Body : Cmd :=
  CALL "add_u" [V "b" + 0, V "b$b", V "b$e", BV.cast 8 (V "v"), 1] ;;
  G "ret_add_u8" ::= G "ret_add_u" ;;
  RET

def add_b128Body : Cmd :=
  "ll" ::= 0 ;;
  "cp" ::= V "v" ;;
  WHILE (V "cp" >? 0) (
    "ll" ::= BV.add 32 (V "ll") 1 ;;
    "cp" ::= BV.lshr 64 (V "cp") 7) ;;
  WHEN (V "ll" ==? 0) ("ll" ::= 1) ;;
  "i" ::= BV.sub 32 (V "ll") 1 ;;
  WHILE (V "i" <? V "ll") (
    "x" ::= BV.band 8 (BV.lshr 64 (V "v") (BV.mul 32 7 (V "i"))) 127 ;;
    WHEN (V "i" !=? 0) ("x" ::= BV.bor 8 (V "x") 128) ;;
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", V "x"] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_b128" ::= 0 ;;
      RET) ;;
    "i" ::= BV.sub 32 (V "i") 1) ;;
  G "ret_add_b128" ::= 1 ;;
  RET

def add_subBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("$a" ::= V "b" + 0 ;;
    ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
    "c" ::= A "mem" (V "$a") ;;
    "c$b" ::= A "mbase" (V "$a") ;;
    "c$e" ::= A "mend" (V "$a")) ;;
   ASSERT (V "c" ==? 0) ;;
   ASSERT (V "wide" ==? 0 ||? V "ll" ==? 1) ;;
   CALL "base_of" [V "b" + 0, V "b$b", V "b$e"] ;;
   ("s" ::= G "ret_base_of" + 0 ;;
    "s$b" ::= G "ret_base_of$b" ;;
    "s$e" ::= G "ret_base_of$e") ;;
   ("$a" ::= V "s" + 8 ;;
    ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
    "off" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   (CALL "alloca" [8] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "add_b" [V "s" + 0, V "s$b", V "s$e", V "pp" + 0, V "pp$b", V "pp$e", V "ll"] ;;
   WHEN (G "ret_add_b" ==? 0) (
     G "ret_add_sub" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
    "pb" ::= A "mem" (V "$a") ;;
    "pb$b" ::= A "mbase" (V "$a") ;;
    "pb$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "ll" !=? 0) (CALL "memset" [V "pb" + 0, V "pb$b", V "pb$e", 0, V "ll"]) ;;
   CALL "zero_b" [V "oc" + 0, V "oc$b", V "oc$e"] ;;
   ("$v" ::= 1 ;;
    "$a" ::= V "oc" + 8 ;;
    ASSERT (V "oc$b" <=? V "oc" + 8 &&? V "oc" + 8 + 1 <=? V "oc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= V "s" ;;
    "$a" ::= V "oc" + 16 ;;
    ASSERT (V "oc$b" <=? V "oc" + 16 &&? V "oc" + 16 + 8 <=? V "oc$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "s$b" ;;
    "mend"⟦V "$a"⟧ ::= V "s$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$v" ::= V "off" ;;
    "$a" ::= V "oc" + 24 ;;
    ASSERT (V "oc$b" <=? V "oc" + 24 &&? V "oc" + 24 + 8 <=? V "oc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= V "ll" ;;
    "$a" ::= V "oc" + 32 ;;
    ASSERT (V "oc$b" <=? V "oc" + 32 &&? V "oc" + 32 + 1 <=? V "oc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$a" ::= V "oc" + 33 ;;
    ASSERT (V "oc$b" <=? V "oc" + 33 &&? V "oc" + 33 + 1 <=? V "oc$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$v" ::= BV.bor 8 (BV.band 8 (V "x") 254) (BV.band 8 (V "wide") 1) ;;
    "$a" ::= V "oc" + 33 ;;
    ASSERT (V "oc$b" <=? V "oc" + 33 &&? V "oc" + 33 + 1 <=? V "oc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= V "oc" ;;
    "$a" ::= V "b" + 0 ;;
    ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "oc$b" ;;
    "mend"⟦V "$a"⟧ ::= V "oc$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   G "ret_add_sub" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_uint_tagBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [48] ;;
    "ch" ::= G "ret_alloca" + 0 ;;
    "ch$b" ::= G "ret_alloca$b" ;;
    "ch$e" ::= G "ret_alloca$e") ;;
   "begun" ::= 0 ;;
   CALL "add_tagged" [V "b" + 0, V "b$b", V "b$e", V "ch" + 0, V "ch$b", V "ch$e", V "t"] ;;
   WHEN (G "ret_add_tagged" ==? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_uint_tag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 8) (
     "x" ::= BV.band 8 (BV.lshr 64 (V "v") (BV.mul 64 8 (BV.sub 64 7 (V "i")))) 255 ;;
     IF (V "begun" ==? 0 &&? V "x" ==? 0) (
       SKIP) (
       WHEN (V "begun" ==? 0) (
         WHEN (BV.band 8 (V "x") 128 !=? 0) (
           CALL "add_u8" [V "ch" + 0, V "ch$b", V "ch$e", 0] ;;
           WHEN (G "ret_add_u8" ==? 0) (
             CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
             G "ret_add_uint_tag" ::= 0 ;;
             G "stk_top" ::= V "$sp" ;;
             RET)) ;;
         "begun" ::= 1) ;;
       CALL "add_u8" [V "ch" + 0, V "ch$b", V "ch$e", V "x"] ;;
       WHEN (G "ret_add_u8" ==? 0) (
         CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
         G "ret_add_uint_tag" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     "i" ::= BV.add 64 (V "i") 1) ;;
   WHEN (V "begun" ==? 0) (
     CALL "add_u8" [V "ch" + 0, V "ch$b", V "ch$e", 0] ;;
     WHEN (G "ret_add_u8" ==? 0) (
       CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
       G "ret_add_uint_tag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
   G "ret_add_uint_tag" ::= G "ret_flush_b" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_int_tagBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (WHEN (V "v" >=? 0) (
     CALL "add_uint_tag" [V "b" + 0, V "b$b", V "b$e", V "v", V "t"] ;;
     G "ret_add_int_tag" ::= G "ret_add_uint_tag" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "alloca" [8] ;;
    "bs" ::= G "ret_alloca" + 0 ;;
    "bs$b" ::= G "ret_alloca$b" ;;
    "bs$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= BV.cast 64 (V "v") ;;
    "$a" ::= V "bs" + 0 ;;
    ASSERT (V "bs$b" <=? V "bs" + 0 &&? V "bs" + 0 + 8 <=? V "bs$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   "st" ::= 7 ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1 &&? V "st" >? 0) (
     ("$a" ::= V "bs" + V "st" ;;
      ASSERT (V "bs$b" <=? V "bs" + V "st" &&? V "bs" + V "st" + 1 <=? V "bs$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 255) (
       ("$a" ::= V "bs" + (V "st" - 1) ;;
        ASSERT (V "bs$b" <=? V "bs" + (V "st" - 1) &&? V "bs" + (V "st" - 1) + 1 <=? V "bs$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (BV.band 8 (V "y") 128 !=? 0) ("st" ::= V "st" - 1) ("go" ::= 0)) (
       "go" ::= 0)) ;;
   (CALL "alloca" [48] ;;
    "ch" ::= G "ret_alloca" + 0 ;;
    "ch$b" ::= G "ret_alloca$b" ;;
    "ch$e" ::= G "ret_alloca$e") ;;
   CALL "add_tagged" [V "b" + 0, V "b$b", V "b$e", V "ch" + 0, V "ch$b", V "ch$e", V "t"] ;;
   WHEN (G "ret_add_tagged" ==? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_int_tag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= V "st" ;;
   WHILE (V "i" >=? 0) (
     ("$a" ::= V "bs" + V "i" ;;
      ASSERT (V "bs$b" <=? V "bs" + V "i" &&? V "bs" + V "i" + 1 <=? V "bs$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "add_u8" [V "ch" + 0, V "ch$b", V "ch$e", V "x"] ;;
     WHEN (G "ret_add_u8" ==? 0) (
       CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
       G "ret_add_int_tag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "i" ::= V "i" - 1) ;;
   CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
   G "ret_add_int_tag" ::= G "ret_flush_b" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def on_errBody : Cmd :=
  CALL "base_of" [V "b" + 0, V "b$b", V "b$e"] ;;
  ("s" ::= G "ret_base_of" + 0 ;;
   "s$b" ::= G "ret_base_of$b" ;;
   "s$e" ::= G "ret_base_of$e") ;;
  (("$a" ::= V "s" + 24 ;;
    ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   "$v" ::= BV.bor 8 (V "x") 2 ;;
   "$a" ::= V "s" + 24 ;;
   ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  "$v" ::= V "z" ;;
  "$a" ::= V "b" + 0 ;;
  ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
  "mend"⟦V "$a"⟧ ::= V "z$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def add_itemBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [48] ;;
    "ch" ::= G "ret_alloca" + 0 ;;
    "ch$b" ::= G "ret_alloca$b" ;;
    "ch$e" ::= G "ret_alloca$e") ;;
   CALL "add_tagged" [V "b" + 0, V "b$b", V "b$e", V "ch" + 0, V "ch$b", V "ch$e", V "t"] ;;
   WHEN (G "ret_add_tagged" ==? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_item" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "add_bytes" [V "ch" + 0, V "ch$b", V "ch$e", V "d" + 0, V "d$b", V "d$e", V "len"] ;;
   WHEN (G "ret_add_bytes" ==? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_item" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
   WHEN (G "ret_flush_b" ==? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_item" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   G "ret_add_item" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_spaceBody : Cmd :=
  CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  WHEN (G "ret_flush_b" ==? 0) (
    G "ret_add_space" ::= 0 ;;
    RET) ;;
  CALL "base_of" [V "b" + 0, V "b$b", V "b$e"] ;;
  ("s" ::= G "ret_base_of" + 0 ;;
   "s$b" ::= G "ret_base_of$b" ;;
   "s$e" ::= G "ret_base_of$e") ;;
  CALL "add_b" [V "s" + 0, V "s$b", V "s$e", V "od" + 0, V "od$b", V "od$e", V "len"] ;;
  WHEN (G "ret_add_b" ==? 0) (
    G "ret_add_space" ::= 0 ;;
    RET) ;;
  G "ret_add_space" ::= 1 ;;
  RET

def base_ofBody : Cmd :=
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" !=? 0) (
    ("$a" ::= V "b" + 16 ;;
     ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    (G "ret_base_of" ::= V "q" + 0 ;;
     G "ret_base_of$b" ::= V "q$b" ;;
     G "ret_base_of$e" ::= V "q$e") ;;
    RET) ;;
  ("q" ::= V "b" + 16 ;;
   "q$b" ::= V "b$b" ;;
   "q$e" ::= V "b$e") ;;
  (G "ret_base_of" ::= V "q" + 0 ;;
   G "ret_base_of$b" ::= V "q$b" ;;
   G "ret_base_of$e" ::= V "q$e") ;;
  RET

def add_bBody : Cmd :=
  CALL "reserve_b" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", V "len"] ;;
  WHEN (G "ret_reserve_b" ==? 0) (
    G "ret_add_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "l") (V "len") ;;
   "$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_add_b" ::= 1 ;;
  RET

def drop_bBody : Cmd :=
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ASSERT (V "x" ==? 0) ;;
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" !=? 0) RET ;;
  ("$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "x") 1 !=? 0) (
    ("$a" ::= V "b" + (16 + 0) ;;
     ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    CALL "free" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
    ("z" ::= 0 ;;
     "z$b" ::= 0 ;;
     "z$e" ::= 0) ;;
    "$v" ::= V "z" ;;
    "$a" ::= V "b" + (16 + 0) ;;
    ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
    "mend"⟦V "$a"⟧ ::= V "z$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP)

def add_uBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "op" ::= G "ret_alloca" + 0 ;;
    "op$b" ::= G "ret_alloca$b" ;;
    "op$e" ::= G "ret_alloca$e") ;;
   CALL "add_space" [V "b" + 0, V "b$b", V "b$e", V "op" + 0, V "op$b", V "op$e", V "ll"] ;;
   WHEN (G "ret_add_space" ==? 0) (
     G "ret_add_u" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= BV.sub 64 (V "ll") 1 ;;
   WHILE (V "i" <? V "ll") (
     ("$a" ::= V "op" + 0 ;;
      ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 8 <=? V "op$e") ;;
      "o" ::= A "mem" (V "$a") ;;
      "o$b" ::= A "mbase" (V "$a") ;;
      "o$e" ::= A "mend" (V "$a")) ;;
     ("$v" ::= BV.cast 8 (V "v") ;;
      "$a" ::= V "o" + V "i" ;;
      ASSERT (V "o$b" <=? V "o" + V "i" &&? V "o" + V "i" + 1 <=? V "o$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "v" ::= BV.lshr 64 (V "v") 8 ;;
     "i" ::= BV.sub 64 (V "i") 1) ;;
   WHEN (V "v" !=? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_u" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   G "ret_add_u" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_bytesBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "op" ::= G "ret_alloca" + 0 ;;
    "op$b" ::= G "ret_alloca$b" ;;
    "op$e" ::= G "ret_alloca$e") ;;
   CALL "add_space" [V "b" + 0, V "b$b", V "b$e", V "op" + 0, V "op$b", V "op$e", V "len"] ;;
   WHEN (G "ret_add_space" ==? 0) (
     G "ret_add_bytes" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "op" + 0 ;;
    ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 8 <=? V "op$e") ;;
    "o" ::= A "mem" (V "$a") ;;
    "o$b" ::= A "mbase" (V "$a") ;;
    "o$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "len" !=? 0) (
     CALL "memcpy" [V "o" + 0, V "o$b", V "o$e", V "d" + 0, V "d$b", V "d$e", V "len"]) ;;
   G "ret_add_bytes" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def reserve_bBody : Cmd :=
  WHEN (V "s" ==? 0) (
    G "ret_reserve_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "nl" ::= BV.add 64 (V "l") (V "len") ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "nl" <? V "l") (
    (("$a" ::= V "s" + 24 ;;
      ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= BV.bor 8 (V "x") 2 ;;
     "$a" ::= V "s" + 24 ;;
     ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_reserve_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 16 ;;
   ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 8 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "c" <? V "nl") (
    ("$a" ::= V "s" + 24 ;;
     ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 8 (V "x") 1 ==? 0) (
      (("$a" ::= V "s" + 24 ;;
        ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "$v" ::= BV.bor 8 (V "x") 2 ;;
       "$a" ::= V "s" + 24 ;;
       ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_reserve_b" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "s" + 16 ;;
     ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 8 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "nc" ::= BV.mul 64 (V "c") 2 ;;
    ("$a" ::= V "s" + 16 ;;
     ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 8 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "nc" <? V "c" ||? V "nc" <? V "nl") ("nc" ::= V "nl") ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    CALL "realloc" [V "buf" + 0, V "buf$b", V "buf$e", V "nc"] ;;
    ("nb" ::= G "ret_realloc" + 0 ;;
     "nb$b" ::= G "ret_realloc$b" ;;
     "nb$e" ::= G "ret_realloc$e") ;;
    WHEN (V "nb" ==? 0) (
      (("$a" ::= V "s" + 24 ;;
        ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "$v" ::= BV.bor 8 (V "x") 2 ;;
       "$a" ::= V "s" + 24 ;;
       ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_reserve_b" ::= 0 ;;
      RET) ;;
    ("$v" ::= V "nb" ;;
     "$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "nb$b" ;;
     "mend"⟦V "$a"⟧ ::= V "nb$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= V "nc" ;;
    "$a" ::= V "s" + 16 ;;
    ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 8 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  WHEN (V "out" !=? 0) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "s" + 8 ;;
     ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("q" ::= V "q" + V "l" ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    "$v" ::= V "q" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "q$b" ;;
    "mend"⟦V "$a"⟧ ::= V "q$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
  G "ret_reserve_b" ::= 1 ;;
  RET

/-- The first input byte is the size of a heap buffer that a constant-size builder writes
into; a view over the rest. Then up to 32 steps, each
taking a byte `op` from the view; `op % 8` selects: an
element child (up to 8 levels, children in a heap array of 8 builders) whose
tag comes from the next byte `a` (class bits `a & 0xe0`, number `a & 0x1f`,
or `31 + ` the byte after when that is 31); an unsigned or a signed integer
`(b1 << 8 ((op >> 3) % 8)) | b2` from the next two bytes; a boolean
`op & 8`; an octet string of the next `op / 8` bytes; `8 (op / 8)` zero
bytes; going back to the parent; or a flush. A missing byte reads as 0. Each
result is logged; the run stops at the first failure. Then the builder is
finished without an output pointer. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_open_given" : GVar), ("ret_take_u8" : GVar), ("ret_add_tagged" : GVar), ("ret_add_uint" : GVar), ("ret_add_int" : GVar), ("ret_add_flag" : GVar), ("ret_add_octets" : GVar), ("ret_skip_n" : GVar), ("ret_add_zeros" : GVar), ("ret_flush_b" : GVar), ("ret_finish_b" : GVar), ("ret_zero_b" : GVar), ("ret_start_b" : GVar), ("ret_take_n" : GVar), ("ret_add_u8" : GVar), ("ret_add_b128" : GVar), ("ret_add_sub" : GVar), ("ret_add_uint_tag" : GVar), ("ret_add_int_tag" : GVar), ("ret_on_err" : GVar), ("ret_add_item" : GVar), ("ret_add_space" : GVar), ("ret_base_of" : GVar), ("ret_base_of$b" : GVar), ("ret_base_of$e" : GVar), ("ret_add_b" : GVar), ("ret_drop_b" : GVar), ("ret_add_u" : GVar), ("ret_add_bytes" : GVar), ("ret_reserve_b" : GVar), ("h_nl" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar), ("h_stage" : GVar), ("h_cap" : GVar), ("h_f" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("h_buf" : GVar), ("h_buf$b" : GVar), ("h_buf$e" : GVar), ("h_root" : GVar), ("h_root$b" : GVar), ("h_root$e" : GVar), ("h_kids" : GVar), ("h_kids$b" : GVar), ("h_kids$e" : GVar), ("h_lenp" : GVar), ("h_lenp$b" : GVar), ("h_lenp$e" : GVar)]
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
    (("main", proc [] [("op" : Var), ("op$b" : Var), ("op$e" : Var), ("ap" : Var), ("ap$b" : Var), ("ap$e" : Var), ("b1p" : Var), ("b1p$b" : Var), ("b1p$e" : Var), ("b2p" : Var), ("b2p$b" : Var), ("b2p$e" : Var), ("cur" : Var), ("cur$b" : Var), ("cur$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("k" : Var), ("go" : Var), ("o" : Var), ("a" : Var), ("b1" : Var), ("b2" : Var), ("num" : Var), ("t" : Var), ("v" : Var), ("r" : Var), ("x" : Var), ("m" : Var), ("depth" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] mainBody) : PName × Proc),
    (("open_given", proc ["b", "b$b", "b$e", "buf", "buf$b", "buf$e", "len"] ["$a", "$v"] open_givenBody) : PName × Proc),
    (("take_u8", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["pp", "pp$b", "pp$e", "d", "d$b", "d$e", "c", "$a", "$v", "$sp"] take_u8Body) : PName × Proc),
    (("add_tagged", proc ["b", "b$b", "b$e", "oc", "oc$b", "oc$e", "t"] ["tb", "num", "$a", "$v"] add_taggedBody) : PName × Proc),
    (("add_uint", proc ["b", "b$b", "b$e", "v"] ["$a", "$v"] add_uintBody) : PName × Proc),
    (("add_int", proc ["b", "b$b", "b$e", "v"] ["$a", "$v"] add_intBody) : PName × Proc),
    (("add_flag", proc ["b", "b$b", "b$e", "v"] ["ch", "ch$b", "ch$e", "$a", "$v", "$sp"] add_flagBody) : PName × Proc),
    (("add_octets", proc ["b", "b$b", "b$e", "d", "d$b", "d$e", "len"] ["$a", "$v"] add_octetsBody) : PName × Proc),
    (("skip_n", proc ["s", "s$b", "s$e", "n"] ["pp", "pp$b", "pp$e", "$a", "$v", "$sp"] skip_nBody) : PName × Proc),
    (("add_zeros", proc ["b", "b$b", "b$e", "len"] ["op", "op$b", "op$e", "o", "o$b", "o$e", "$a", "$v", "$sp"] add_zerosBody) : PName × Proc),
    (("flush_b", proc ["b", "b$b", "b$e"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("k" : Var), ("k$b" : Var), ("k$e" : Var), ("kb" : Var), ("kb$b" : Var), ("kb$e" : Var), ("buf" : Var), ("buf$b" : Var), ("buf$e" : Var), ("x" : Var), ("start" : Var), ("o" : Var), ("p" : Var), ("len" : Var), ("ll" : Var), ("ilb" : Var), ("eb" : Var), ("i" : Var), ("l" : Var), ("$a" : Var), ("$v" : Var)] flush_bBody) : PName × Proc),
    (("finish_b", proc ["b", "b$b", "b$e", "od", "od$b", "od$e", "ol", "ol$b", "ol$e"] ["buf", "buf$b", "buf$e", "z", "z$b", "z$e", "x", "l", "$a", "$v"] finish_bBody) : PName × Proc),
    (("zero_b", proc ["b", "b$b", "b$e"] ["$a", "$v"] zero_bBody) : PName × Proc),
    (("start_b", proc ["b", "b$b", "b$e", "buf", "buf$b", "buf$e", "cap", "grow"] ["z", "z$b", "z$e", "x", "$a", "$v"] start_bBody) : PName × Proc),
    (("take_n", proc ["s", "s$b", "s$e", "pp", "pp$b", "pp$e", "n"] ["d", "d$b", "d$e", "l", "$a", "$v"] take_nBody) : PName × Proc),
    (("add_u8", proc ["b", "b$b", "b$e", "v"] ["$a", "$v"] add_u8Body) : PName × Proc),
    (("add_b128", proc ["b", "b$b", "b$e", "v"] ["ll", "cp", "i", "x", "$a", "$v"] add_b128Body) : PName × Proc),
    (("add_sub", proc ["b", "b$b", "b$e", "oc", "oc$b", "oc$e", "ll", "wide"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("pp" : Var), ("pp$b" : Var), ("pp$e" : Var), ("pb" : Var), ("pb$b" : Var), ("pb$e" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("off" : Var), ("x" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] add_subBody) : PName × Proc),
    (("add_uint_tag", proc ["b", "b$b", "b$e", "v", "t"] ["ch", "ch$b", "ch$e", "begun", "i", "x", "$a", "$v", "$sp"] add_uint_tagBody) : PName × Proc),
    (("add_int_tag", proc ["b", "b$b", "b$e", "v", "t"] ["bs", "bs$b", "bs$e", "ch", "ch$b", "ch$e", "st", "x", "y", "go", "i", "$a", "$v", "$sp"] add_int_tagBody) : PName × Proc),
    (("on_err", proc ["b", "b$b", "b$e"] ["s", "s$b", "s$e", "z", "z$b", "z$e", "x", "$a", "$v"] on_errBody) : PName × Proc),
    (("add_item", proc ["b", "b$b", "b$e", "t", "d", "d$b", "d$e", "len"] ["ch", "ch$b", "ch$e", "$a", "$v", "$sp"] add_itemBody) : PName × Proc),
    (("add_space", proc ["b", "b$b", "b$e", "od", "od$b", "od$e", "len"] ["s", "s$b", "s$e", "$a", "$v"] add_spaceBody) : PName × Proc),
    (("base_of", proc ["b", "b$b", "b$e"] ["q", "q$b", "q$e", "x", "$a", "$v"] base_ofBody) : PName × Proc),
    (("add_b", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "len"] ["l", "$a", "$v"] add_bBody) : PName × Proc),
    (("drop_b", proc ["b", "b$b", "b$e"] ["buf", "buf$b", "buf$e", "z", "z$b", "z$e", "x", "$a", "$v"] drop_bBody) : PName × Proc),
    (("add_u", proc ["b", "b$b", "b$e", "v", "ll"] ["op", "op$b", "op$e", "o", "o$b", "o$e", "i", "$a", "$v", "$sp"] add_uBody) : PName × Proc),
    (("add_bytes", proc ["b", "b$b", "b$e", "d", "d$b", "d$e", "len"] ["op", "op$b", "op$e", "o", "o$b", "o$e", "$a", "$v", "$sp"] add_bytesBody) : PName × Proc),
    (("reserve_b", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "len"] ["buf", "buf$b", "buf$e", "nb", "nb$b", "nb$e", "q", "q$b", "q$e", "l", "nl", "c", "nc", "x", "$a", "$v"] reserve_bBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T650
