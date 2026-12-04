/-
  memsafe benchmark `memsafe_549`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T549Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T549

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
  CALL "init_res_hdr" [] ;;
  CALL "init_res_sym" [] ;;
  CALL "init_res_dist" [] ;;
  CALL "init_hdr_perm" [] ;;
  (CALL "malloc" [11568] ;;
   (G "h_dec" ::= G "ret_malloc" + 0 ;;
    G "h_dec$b" ::= G "ret_malloc$b" ;;
    G "h_dec$e" ::= G "ret_malloc$e") ;;
   CALL "memset" [G "h_dec" + 0, G "h_dec$b", G "h_dec$e", 0, 11568]) ;;
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    G "h_short" ::= 0 ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_cap" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "malloc" [G "$n" - 1] ;;
    (G "h_src" ::= G "ret_malloc" + 0 ;;
     G "h_src$b" ::= G "ret_malloc$b" ;;
     G "h_src$e" ::= G "ret_malloc$e") ;;
    CALL "memcpy" [G "h_src" + 0, G "h_src$b", G "h_src$e", G "$in" + 1, G "$in$b", G "$in$e", G "$n" - 1] ;;
    CALL "calloc" [G "h_cap", 1] ;;
    (G "h_out" ::= G "ret_calloc" + 0 ;;
     G "h_out$b" ::= G "ret_calloc$b" ;;
     G "h_out$e" ::= G "ret_calloc$e") ;;
    (CALL "calloc" [1, 8] ;;
     (G "h_in_used" ::= G "ret_calloc" + 0 ;;
      G "h_in_used$b" ::= G "ret_calloc$b" ;;
      G "h_in_used$e" ::= G "ret_calloc$e") ;;
     CALL "calloc" [1, 8] ;;
     G "h_out_used" ::= G "ret_calloc" + 0 ;;
     G "h_out_used$b" ::= G "ret_calloc$b" ;;
     G "h_out_used$e" ::= G "ret_calloc$e") ;;
    CALL "unpack_stream" [(G "h_dec" + 0 : Expr), (G "h_dec$b" : Expr), (G "h_dec$e" : Expr), (G "h_src" + 0 : Expr), (G "h_src$b" : Expr), (G "h_src$e" : Expr), (G "$n" - 1 : Expr), (G "h_out" + 0 : Expr), (G "h_out$b" : Expr), (G "h_out$e" : Expr), (G "h_cap" : Expr), (G "h_in_used" + 0 : Expr), (G "h_in_used$b" : Expr), (G "h_in_used$e" : Expr), (G "h_out_used" + 0 : Expr), (G "h_out_used$b" : Expr), (G "h_out_used$e" : Expr)])

def unpack_streamBody : Cmd :=
  ("op" ::= V "out" + 0 ;;
   "op$b" ::= V "out$b" ;;
   "op$e" ::= V "out$e") ;;
  ("olim" ::= V "op" + V "out_cap" ;;
   "olim$b" ::= V "op$b" ;;
   "olim$e" ::= V "op$e") ;;
  "x" ::= V "out_cap" ;;
  WHEN (V "x" >? 299) ("x" ::= 299) ;;
  ("ofl" ::= V "olim" + -V "x" ;;
   "ofl$b" ::= V "olim$b" ;;
   "ofl$e" ::= V "olim$e") ;;
  ("ip" ::= V "in" + 0 ;;
   "ip$b" ::= V "in$b" ;;
   "ip$e" ::= V "in$e") ;;
  ("ilim" ::= V "ip" + V "in_bytes" ;;
   "ilim$b" ::= V "ip$b" ;;
   "ilim$e" ::= V "ip$e") ;;
  "x" ::= V "in_bytes" ;;
  WHEN (V "x" >? 25) ("x" ::= 25) ;;
  ("ifl" ::= V "ilim" + -V "x" ;;
   "ifl$b" ::= V "ilim$b" ;;
   "ifl$e" ::= V "ilim$e") ;;
  "acc" ::= 0 ;;
  "nbits" ::= 0 ;;
  "past" ::= 0 ;;
  "again" ::= 1 ;;
  WHILE (V "again" ==? 1) (
    IF (BV.ule 64 8 (V "ilim" - V "ip")) (
      ("$a" ::= V "ip" + 0 ;;
       ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 8 <=? V "ip$e") ;;
       "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "acc" ::= BV.bor 64 (V "acc") (BV.shl 64 (V "w") (BV.cast 8 (V "nbits"))) ;;
      ("ip" ::= V "ip" + 7 ;;
       "ip$b" ::= V "ip$b" ;;
       "ip$e" ::= V "ip$e") ;;
      ("ip" ::= V "ip" + -BV.band 32 (BV.lshr 32 (V "nbits") 3) 7 ;;
       "ip$b" ::= V "ip$b" ;;
       "ip$e" ::= V "ip$e") ;;
      "nbits" ::= BV.bor 32 (V "nbits") 56) (
      WHILE (BV.cast 8 (V "nbits") <? 56) (
        IF (V "ip" !=? V "ilim") (
          ("$a" ::= V "ip" + 0 ;;
           ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("ip" ::= V "ip" + 1 ;;
           "ip$b" ::= V "ip$b" ;;
           "ip$e" ::= V "ip$e") ;;
          "acc" ::= BV.bor 64 (V "acc") (BV.shl 64 (V "w") (BV.cast 8 (V "nbits")))) (
          "past" ::= BV.add 64 (V "past") 1 ;;
          WHEN (V "past" >? 8) (
            G "ret_unpack_stream" ::= 1 ;;
            RET)) ;;
        "nbits" ::= BV.add 32 (V "nbits") 8)) ;;
    "last" ::= BV.band 64 (V "acc") 1 ;;
    "kind" ::= BV.band 64 (BV.lshr 64 (V "acc") 1) 3 ;;
    "huff" ::= 1 ;;
    "build" ::= 1 ;;
    IF (V "kind" ==? 2) (
      "nsym" ::= 257 + BV.band 64 (BV.lshr 64 (V "acc") 3) 31 ;;
      "ndist" ::= 1 + BV.band 64 (BV.lshr 64 (V "acc") 8) 31 ;;
      "nhdr" ::= 4 + BV.band 64 (BV.lshr 64 (V "acc") 13) 15 ;;
      ("$v" ::= 0 ;;
       "$a" ::= V "dec" + 11552 ;;
       ASSERT (V "dec$b" <=? V "dec" + 11552 &&? V "dec" + 11552 + 1 <=? V "dec$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "i" ::= 0 ;;
      (("$a" ::= G "g_hdr_perm" + V "i" ;;
        ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + V "i" &&? G "g_hdr_perm" + V "i" + 1 <=? G "g_hdr_perm$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$a" ::= V "dec" + 0 ;;
        "$v" ::= 19 ;;
        ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
        "q" ::= V "$a" ;;
        "q$b" ::= V "$a" ;;
        "q$e" ::= V "$a" + V "$v") ;;
       "$v" ::= BV.band 64 (BV.lshr 64 (V "acc") 17) 7 ;;
       "$a" ::= V "q" + V "x" ;;
       ASSERT (V "q$b" <=? V "q" + V "x" &&? V "q" + V "x" + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("acc" ::= BV.lshr 64 (V "acc") 20 ;;
       "nbits" ::= BV.sub 32 (V "nbits") 20) ;;
      IF (BV.ule 64 8 (V "ilim" - V "ip")) (
        ("$a" ::= V "ip" + 0 ;;
         ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 8 <=? V "ip$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
        "acc" ::= BV.bor 64 (V "acc") (BV.shl 64 (V "w") (BV.cast 8 (V "nbits"))) ;;
        ("ip" ::= V "ip" + 7 ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        ("ip" ::= V "ip" + -BV.band 32 (BV.lshr 32 (V "nbits") 3) 7 ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        "nbits" ::= BV.bor 32 (V "nbits") 56) (
        WHILE (BV.cast 8 (V "nbits") <? 56) (
          IF (V "ip" !=? V "ilim") (
            ("$a" ::= V "ip" + 0 ;;
             ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
             "w" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("ip" ::= V "ip" + 1 ;;
             "ip$b" ::= V "ip$b" ;;
             "ip$e" ::= V "ip$e") ;;
            "acc" ::= BV.bor 64 (V "acc") (BV.shl 64 (V "w") (BV.cast 8 (V "nbits")))) (
            "past" ::= BV.add 64 (V "past") 1 ;;
            WHEN (V "past" >? 8) (
              G "ret_unpack_stream" ::= 1 ;;
              RET)) ;;
          "nbits" ::= BV.add 32 (V "nbits") 8)) ;;
      "i" ::= 1 ;;
      "go" ::= 1 ;;
      WHILE (V "go" ==? 1) (
        (("$a" ::= G "g_hdr_perm" + V "i" ;;
          ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + V "i" &&? G "g_hdr_perm" + V "i" + 1 <=? G "g_hdr_perm$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("$a" ::= V "dec" + 0 ;;
          "$v" ::= 19 ;;
          ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
          "q" ::= V "$a" ;;
          "q$b" ::= V "$a" ;;
          "q$e" ::= V "$a" + V "$v") ;;
         "$v" ::= BV.band 64 (V "acc") 7 ;;
         "$a" ::= V "q" + V "x" ;;
         ASSERT (V "q$b" <=? V "q" + V "x" &&? V "q" + V "x" + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("acc" ::= BV.lshr 64 (V "acc") 3 ;;
         "nbits" ::= BV.sub 32 (V "nbits") 3) ;;
        "i" ::= BV.add 32 (V "i") 1 ;;
        WHEN (V "nhdr" <=? V "i") ("go" ::= 0)) ;;
      WHILE (V "i" <? 19) (
        (("$a" ::= G "g_hdr_perm" + V "i" ;;
          ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + V "i" &&? G "g_hdr_perm" + V "i" + 1 <=? G "g_hdr_perm$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("$a" ::= V "dec" + 0 ;;
          "$v" ::= 19 ;;
          ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
          "q" ::= V "$a" ;;
          "q$b" ::= V "$a" ;;
          "q$e" ::= V "$a" + V "$v") ;;
         "$v" ::= 0 ;;
         "$a" ::= V "q" + V "x" ;;
         ASSERT (V "q$b" <=? V "q" + V "x" &&? V "q" + V "x" + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "i" ::= BV.add 32 (V "i") 1) ;;
      CALL "fill_hdr_table" [V "dec" + 0, V "dec$b", V "dec$e"] ;;
      WHEN (!? (G "ret_fill_hdr_table" !=? 0)) (
        G "ret_unpack_stream" ::= 1 ;;
        RET) ;;
      "i" ::= 0 ;;
      "go" ::= 1 ;;
      WHILE (V "go" ==? 1) (
        WHEN (BV.cast 8 (V "nbits") <? 14) (
          IF (BV.ule 64 8 (V "ilim" - V "ip")) (
            ("$a" ::= V "ip" + 0 ;;
             ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 8 <=? V "ip$e") ;;
             "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
            "acc" ::= BV.bor 64 (V "acc") (BV.shl 64 (V "w") (BV.cast 8 (V "nbits"))) ;;
            ("ip" ::= V "ip" + 7 ;;
             "ip$b" ::= V "ip$b" ;;
             "ip$e" ::= V "ip$e") ;;
            ("ip" ::= V "ip" + -BV.band 32 (BV.lshr 32 (V "nbits") 3) 7 ;;
             "ip$b" ::= V "ip$b" ;;
             "ip$e" ::= V "ip$e") ;;
            "nbits" ::= BV.bor 32 (V "nbits") 56) (
            WHILE (BV.cast 8 (V "nbits") <? 56) (
              IF (V "ip" !=? V "ilim") (
                ("$a" ::= V "ip" + 0 ;;
                 ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
                 "w" ::= A "mem" (V "$a") + 256 * 0) ;;
                ("ip" ::= V "ip" + 1 ;;
                 "ip$b" ::= V "ip$b" ;;
                 "ip$e" ::= V "ip$e") ;;
                "acc" ::= BV.bor 64 (V "acc") (BV.shl 64 (V "w") (BV.cast 8 (V "nbits")))) (
                "past" ::= BV.add 64 (V "past") 1 ;;
                WHEN (V "past" >? 8) (
                  G "ret_unpack_stream" ::= 1 ;;
                  RET)) ;;
              "nbits" ::= BV.add 32 (V "nbits") 8))) ;;
        ("$a" ::= V "dec" + 460 ;;
         "$v" ::= 512 ;;
         ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$a" ::= V "q" + 4 * BV.band 64 (V "acc") 127 ;;
         ASSERT (V "q$b" <=? V "q" + 4 * BV.band 64 (V "acc") 127 &&? V "q" + 4 * BV.band 64 (V "acc") 127 + 4 <=? V "q$e") ;;
         "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("acc" ::= BV.lshr 64 (V "acc") (BV.cast 8 (V "entry")) ;;
         "nbits" ::= BV.sub 32 (V "nbits") (V "entry")) ;;
        "psym" ::= BV.lshr 32 (V "entry") 16 ;;
        IF (V "psym" <? 16) (
          (("$a" ::= V "dec" + 0 ;;
            "$v" ::= 457 ;;
            ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
            "q" ::= V "$a" ;;
            "q$b" ::= V "$a" ;;
            "q$e" ::= V "$a" + V "$v") ;;
           "$v" ::= V "psym" ;;
           "$a" ::= V "q" + (V "i" + 0) ;;
           ASSERT (V "q$b" <=? V "q" + (V "i" + 0) &&? V "q" + (V "i" + 0) + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "i" ::= BV.add 32 (V "i") 1) (
          IF (V "psym" ==? 16) (
            WHEN (!? (V "i" !=? 0)) (
              G "ret_unpack_stream" ::= 1 ;;
              RET) ;;
            ("$a" ::= V "dec" + 0 ;;
             "$v" ::= 457 ;;
             ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
             "q" ::= V "$a" ;;
             "q$b" ::= V "$a" ;;
             "q$e" ::= V "$a" + V "$v") ;;
            ("$a" ::= V "q" + (V "i" - 1) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" - 1) &&? V "q" + (V "i" - 1) + 1 <=? V "q$e") ;;
             "rval" ::= A "mem" (V "$a") + 256 * 0) ;;
            "reps" ::= 3 + BV.band 64 (V "acc") 3 ;;
            ("acc" ::= BV.lshr 64 (V "acc") 2 ;;
             "nbits" ::= BV.sub 32 (V "nbits") 2) ;;
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= V "rval" ;;
             "$a" ::= V "q" + (V "i" + 0) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 0) &&? V "q" + (V "i" + 0) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= V "rval" ;;
             "$a" ::= V "q" + (V "i" + 1) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 1) &&? V "q" + (V "i" + 1) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= V "rval" ;;
             "$a" ::= V "q" + (V "i" + 2) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 2) &&? V "q" + (V "i" + 2) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= V "rval" ;;
             "$a" ::= V "q" + (V "i" + 3) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 3) &&? V "q" + (V "i" + 3) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= V "rval" ;;
             "$a" ::= V "q" + (V "i" + 4) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 4) &&? V "q" + (V "i" + 4) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= V "rval" ;;
             "$a" ::= V "q" + (V "i" + 5) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 5) &&? V "q" + (V "i" + 5) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "i" ::= BV.add 32 (V "i") (V "reps")) (
            IF (V "psym" ==? 17) (
              "reps" ::= 3 + BV.band 64 (V "acc") 7 ;;
              ("acc" ::= BV.lshr 64 (V "acc") 3 ;;
               "nbits" ::= BV.sub 32 (V "nbits") 3) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 0) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 0) &&? V "q" + (V "i" + 0) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 1) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 1) &&? V "q" + (V "i" + 1) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 2) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 2) &&? V "q" + (V "i" + 2) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 3) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 3) &&? V "q" + (V "i" + 3) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 4) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 4) &&? V "q" + (V "i" + 4) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 5) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 5) &&? V "q" + (V "i" + 5) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 6) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 6) &&? V "q" + (V "i" + 6) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 7) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 7) &&? V "q" + (V "i" + 7) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 8) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 8) &&? V "q" + (V "i" + 8) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              (("$a" ::= V "dec" + 0 ;;
                "$v" ::= 457 ;;
                ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
                "q" ::= V "$a" ;;
                "q$b" ::= V "$a" ;;
                "q$e" ::= V "$a" + V "$v") ;;
               "$v" ::= 0 ;;
               "$a" ::= V "q" + (V "i" + 9) ;;
               ASSERT (V "q$b" <=? V "q" + (V "i" + 9) &&? V "q" + (V "i" + 9) + 1 <=? V "q$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "i" ::= BV.add 32 (V "i") (V "reps")) (
              "reps" ::= 11 + BV.band 64 (V "acc") 127 ;;
              ("acc" ::= BV.lshr 64 (V "acc") 7 ;;
               "nbits" ::= BV.sub 32 (V "nbits") 7) ;;
              ("$a" ::= V "dec" + 0 ;;
               "$v" ::= 457 ;;
               ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
               "q" ::= V "$a" ;;
               "q$b" ::= V "$a" ;;
               "q$e" ::= V "$a" + V "$v") ;;
              CALL "memset" [V "q" + V "i", V "q$b", V "q$e", 0, V "reps"] ;;
              "i" ::= BV.add 32 (V "i") (V "reps")))) ;;
        WHEN (V "nsym" + V "ndist" <=? V "i") ("go" ::= 0)) ;;
      WHEN (V "i" !=? V "nsym" + V "ndist") (
        G "ret_unpack_stream" ::= 1 ;;
        RET)) (
      IF (V "kind" ==? 0) (
        "nbits" ::= BV.sub 32 (V "nbits") 3 ;;
        "nbits" ::= BV.cast 8 (V "nbits") ;;
        WHEN (BV.lshr 32 (V "nbits") 3 <? V "past") (
          G "ret_unpack_stream" ::= 1 ;;
          RET) ;;
        ("ip" ::= V "ip" + -BV.sub 64 (BV.lshr 32 (V "nbits") 3) (V "past") ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        "past" ::= 0 ;;
        "acc" ::= 0 ;;
        "nbits" ::= 0 ;;
        WHEN (V "ilim" - V "ip" <? 4) (
          G "ret_unpack_stream" ::= 1 ;;
          RET) ;;
        ("$a" ::= V "ip" + 0 ;;
         ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 2 <=? V "ip$e") ;;
         "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= V "ip" + 2 ;;
         ASSERT (V "ip$b" <=? V "ip" + 2 &&? V "ip" + 2 + 2 <=? V "ip$e") ;;
         "inv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("ip" ::= V "ip" + 4 ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        WHEN (V "len" !=? BV.compl 16 (V "inv")) (
          G "ret_unpack_stream" ::= 1 ;;
          RET) ;;
        WHEN (V "olim" - V "op" <? V "len") (
          G "ret_unpack_stream" ::= 3 ;;
          RET) ;;
        WHEN (V "ilim" - V "ip" <? V "len") (
          G "ret_unpack_stream" ::= 1 ;;
          RET) ;;
        CALL "memcpy" [V "op" + 0, V "op$b", V "op$e", V "ip" + 0, V "ip$b", V "ip$e", V "len"] ;;
        ("ip" ::= V "ip" + V "len" ;;
         "ip$b" ::= V "ip$b" ;;
         "ip$e" ::= V "ip$e") ;;
        ("op" ::= V "op" + V "len" ;;
         "op$b" ::= V "op$b" ;;
         "op$e" ::= V "op$e") ;;
        "huff" ::= 0) (
        WHEN (V "kind" !=? 1) (
          G "ret_unpack_stream" ::= 1 ;;
          RET) ;;
        ("acc" ::= BV.lshr 64 (V "acc") 3 ;;
         "nbits" ::= BV.sub 32 (V "nbits") 3) ;;
        ("$a" ::= V "dec" + 11552 ;;
         ASSERT (V "dec$b" <=? V "dec" + 11552 &&? V "dec" + 11552 + 1 <=? V "dec$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "x" !=? 0) (
          "build" ::= 0) (
          ("$v" ::= 1 ;;
           "$a" ::= V "dec" + 11552 ;;
           ASSERT (V "dec$b" <=? V "dec" + 11552 &&? V "dec" + 11552 + 1 <=? V "dec$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "i" ::= 0 ;;
          WHILE (V "i" <? 144) (
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= 8 ;;
             "$a" ::= V "q" + (V "i" + 0) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 0) &&? V "q" + (V "i" + 0) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "i" ::= BV.add 32 (V "i") 1) ;;
          WHILE (V "i" <? 256) (
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= 9 ;;
             "$a" ::= V "q" + (V "i" + 0) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 0) &&? V "q" + (V "i" + 0) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "i" ::= BV.add 32 (V "i") 1) ;;
          WHILE (V "i" <? 280) (
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= 7 ;;
             "$a" ::= V "q" + (V "i" + 0) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 0) &&? V "q" + (V "i" + 0) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "i" ::= BV.add 32 (V "i") 1) ;;
          WHILE (V "i" <? 288) (
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= 8 ;;
             "$a" ::= V "q" + (V "i" + 0) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 0) &&? V "q" + (V "i" + 0) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "i" ::= BV.add 32 (V "i") 1) ;;
          WHILE (V "i" <? 288 + 32) (
            (("$a" ::= V "dec" + 0 ;;
              "$v" ::= 457 ;;
              ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
              "q" ::= V "$a" ;;
              "q$b" ::= V "$a" ;;
              "q$e" ::= V "$a" + V "$v") ;;
             "$v" ::= 5 ;;
             "$a" ::= V "q" + (V "i" + 0) ;;
             ASSERT (V "q$b" <=? V "q" + (V "i" + 0) &&? V "q" + (V "i" + 0) + 1 <=? V "q$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "i" ::= BV.add 32 (V "i") 1) ;;
          "nsym" ::= 288 ;;
          "ndist" ::= 32))) ;;
    WHEN (V "huff" ==? 1) (
      WHEN (V "build" ==? 1) (
        CALL "fill_dist_table" [V "dec" + 0, V "dec$b", V "dec$e", V "nsym", V "ndist"] ;;
        WHEN (!? (G "ret_fill_dist_table" !=? 0)) (
          G "ret_unpack_stream" ::= 1 ;;
          RET) ;;
        CALL "fill_sym_table" [V "dec" + 0, V "dec$b", V "dec$e", V "nsym", V "ndist"] ;;
        WHEN (!? (G "ret_fill_sym_table" !=? 0)) (
          G "ret_unpack_stream" ::= 1 ;;
          RET)) ;;
      ("$a" ::= V "dec" + 11556 ;;
       ASSERT (V "dec$b" <=? V "dec" + 11556 &&? V "dec" + 11556 + 4 <=? V "dec$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "mask" ::= BV.sub 64 (BV.shl 64 1 (V "x")) 1 ;;
      WHEN (!? (V "ifl" <=? V "ip" ||? V "ofl" <=? V "op")) FAIL ;;
      "go" ::= 1 ;;
      WHILE (V "go" ==? 1) (
        IF (BV.ule 64 8 (V "ilim" - V "ip")) (
          ("$a" ::= V "ip" + 0 ;;
           ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 8 <=? V "ip$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          "acc" ::= BV.bor 64 (V "acc") (BV.shl 64 (V "w") (BV.cast 8 (V "nbits"))) ;;
          ("ip" ::= V "ip" + 7 ;;
           "ip$b" ::= V "ip$b" ;;
           "ip$e" ::= V "ip$e") ;;
          ("ip" ::= V "ip" + -BV.band 32 (BV.lshr 32 (V "nbits") 3) 7 ;;
           "ip$b" ::= V "ip$b" ;;
           "ip$e" ::= V "ip$e") ;;
          "nbits" ::= BV.bor 32 (V "nbits") 56) (
          WHILE (BV.cast 8 (V "nbits") <? 56) (
            IF (V "ip" !=? V "ilim") (
              ("$a" ::= V "ip" + 0 ;;
               ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 1 <=? V "ip$e") ;;
               "w" ::= A "mem" (V "$a") + 256 * 0) ;;
              ("ip" ::= V "ip" + 1 ;;
               "ip$b" ::= V "ip$b" ;;
               "ip$e" ::= V "ip$e") ;;
              "acc" ::= BV.bor 64 (V "acc") (BV.shl 64 (V "w") (BV.cast 8 (V "nbits")))) (
              "past" ::= BV.add 64 (V "past") 1 ;;
              WHEN (V "past" >? 8) (
                G "ret_unpack_stream" ::= 1 ;;
                RET)) ;;
            "nbits" ::= BV.add 32 (V "nbits") 8)) ;;
        ("$a" ::= V "dec" + 0 ;;
         "$v" ::= 9368 ;;
         ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$a" ::= V "q" + 4 * BV.band 64 (V "acc") (V "mask") ;;
         ASSERT (V "q$b" <=? V "q" + 4 * BV.band 64 (V "acc") (V "mask") &&? V "q" + 4 * BV.band 64 (V "acc") (V "mask") + 4 <=? V "q$e") ;;
         "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "acc0" ::= V "acc" ;;
        ("acc" ::= BV.lshr 64 (V "acc") (BV.cast 8 (V "entry")) ;;
         "nbits" ::= BV.sub 32 (V "nbits") (V "entry")) ;;
        WHEN (BV.band 32 (V "entry") 16384 !=? 0) (
          (("$a" ::= V "dec" + 0 ;;
            "$v" ::= 9368 ;;
            ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
            "q" ::= V "$a" ;;
            "q$b" ::= V "$a" ;;
            "q$e" ::= V "$a" + V "$v") ;;
           "$a" ::= V "q" + 4 * (BV.lshr 32 (V "entry") 16 + BV.band 64 (V "acc") (BV.sub 64 (BV.shl 64 1 (BV.band 32 (BV.lshr 32 (V "entry") 8) 63)) 1)) ;;
           ASSERT (V "q$b" <=? V "q" + 4 * (BV.lshr 32 (V "entry") 16 + BV.band 64 (V "acc") (BV.sub 64 (BV.shl 64 1 (BV.band 32 (BV.lshr 32 (V "entry") 8) 63)) 1)) &&? V "q" + 4 * (BV.lshr 32 (V "entry") 16 + BV.band 64 (V "acc") (BV.sub 64 (BV.shl 64 1 (BV.band 32 (BV.lshr 32 (V "entry") 8) 63)) 1)) + 4 <=? V "q$e") ;;
           "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          "acc0" ::= V "acc" ;;
          "acc" ::= BV.lshr 64 (V "acc") (BV.cast 8 (V "entry")) ;;
          "nbits" ::= BV.sub 32 (V "nbits") (V "entry")) ;;
        "length" ::= BV.lshr 32 (V "entry") 16 ;;
        IF (BV.band 32 (V "entry") 2147483648 !=? 0) (
          WHEN (V "op" ==? V "olim") (
            G "ret_unpack_stream" ::= 3 ;;
            RET) ;;
          ("$v" ::= V "length" ;;
           "$a" ::= V "op" + 0 ;;
           ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 1 <=? V "op$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "op" ::= V "op" + 1 ;;
          "op$b" ::= V "op$b" ;;
          "op$e" ::= V "op$e") (
          IF (BV.band 32 (V "entry") 8192 !=? 0) (
            "go" ::= 0) (
            "length" ::= BV.add 32 (V "length") (BV.lshr 64 (BV.band 64 (V "acc0") (BV.sub 64 (BV.shl 64 1 (BV.cast 8 (V "entry"))) 1)) (BV.cast 8 (BV.lshr 32 (V "entry") 8))) ;;
            WHEN (V "olim" - V "op" <? V "length") (
              G "ret_unpack_stream" ::= 3 ;;
              RET) ;;
            ("$a" ::= V "dec" + 9368 ;;
             "$v" ::= 1608 ;;
             ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
             "q" ::= V "$a" ;;
             "q$b" ::= V "$a" ;;
             "q$e" ::= V "$a" + V "$v") ;;
            ("$a" ::= V "q" + 4 * BV.band 64 (V "acc") 255 ;;
             ASSERT (V "q$b" <=? V "q" + 4 * BV.band 64 (V "acc") 255 &&? V "q" + 4 * BV.band 64 (V "acc") 255 + 4 <=? V "q$e") ;;
             "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            WHEN (BV.band 32 (V "entry") 32768 !=? 0) (
              ("acc" ::= BV.lshr 64 (V "acc") 8 ;;
               "nbits" ::= BV.sub 32 (V "nbits") 8) ;;
              ("$a" ::= V "dec" + 9368 ;;
               "$v" ::= 1608 ;;
               ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
               "q" ::= V "$a" ;;
               "q$b" ::= V "$a" ;;
               "q$e" ::= V "$a" + V "$v") ;;
              "$a" ::= V "q" + 4 * (BV.lshr 32 (V "entry") 16 + BV.band 64 (V "acc") (BV.sub 64 (BV.shl 64 1 (BV.band 32 (BV.lshr 32 (V "entry") 8) 63)) 1)) ;;
              ASSERT (V "q$b" <=? V "q" + 4 * (BV.lshr 32 (V "entry") 16 + BV.band 64 (V "acc") (BV.sub 64 (BV.shl 64 1 (BV.band 32 (BV.lshr 32 (V "entry") 8) 63)) 1)) &&? V "q" + 4 * (BV.lshr 32 (V "entry") 16 + BV.band 64 (V "acc") (BV.sub 64 (BV.shl 64 1 (BV.band 32 (BV.lshr 32 (V "entry") 8) 63)) 1)) + 4 <=? V "q$e") ;;
              "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            "offset" ::= BV.lshr 32 (V "entry") 16 ;;
            "offset" ::= BV.add 32 (V "offset") (BV.lshr 64 (BV.band 64 (V "acc") (BV.sub 64 (BV.shl 64 1 (BV.cast 8 (V "entry"))) 1)) (BV.cast 8 (BV.lshr 32 (V "entry") 8))) ;;
            ("acc" ::= BV.lshr 64 (V "acc") (BV.cast 8 (V "entry")) ;;
             "nbits" ::= BV.sub 32 (V "nbits") (V "entry")) ;;
            WHEN (V "op" - V "out" <? V "offset") (
              G "ret_unpack_stream" ::= 1 ;;
              RET) ;;
            ("src" ::= V "op" + -V "offset" ;;
             "src$b" ::= V "op$b" ;;
             "src$e" ::= V "op$e") ;;
            ("dst" ::= V "op" + 0 ;;
             "dst$b" ::= V "op$b" ;;
             "dst$e" ::= V "op$e") ;;
            ("op" ::= V "op" + V "length" ;;
             "op$b" ::= V "op$b" ;;
             "op$e" ::= V "op$e") ;;
            (("$a" ::= V "src" + 0 ;;
              ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("$v" ::= V "c" ;;
              "$a" ::= V "dst" + 0 ;;
              ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             ("src" ::= V "src" + 1 ;;
              "src$b" ::= V "src$b" ;;
              "src$e" ::= V "src$e") ;;
             "dst" ::= V "dst" + 1 ;;
             "dst$b" ::= V "dst$b" ;;
             "dst$e" ::= V "dst$e") ;;
            (("$a" ::= V "src" + 0 ;;
              ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("$v" ::= V "c" ;;
              "$a" ::= V "dst" + 0 ;;
              ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             ("src" ::= V "src" + 1 ;;
              "src$b" ::= V "src$b" ;;
              "src$e" ::= V "src$e") ;;
             "dst" ::= V "dst" + 1 ;;
             "dst$b" ::= V "dst$b" ;;
             "dst$e" ::= V "dst$e") ;;
            (("$a" ::= V "src" + 0 ;;
              ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("$v" ::= V "c" ;;
              "$a" ::= V "dst" + 0 ;;
              ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             ("src" ::= V "src" + 1 ;;
              "src$b" ::= V "src$b" ;;
              "src$e" ::= V "src$e") ;;
             "dst" ::= V "dst" + 1 ;;
             "dst$b" ::= V "dst$b" ;;
             "dst$e" ::= V "dst$e") ;;
            WHILE (V "dst" <? V "op") (
              ("$a" ::= V "src" + 0 ;;
               ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              ("$v" ::= V "c" ;;
               "$a" ::= V "dst" + 0 ;;
               ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              ("src" ::= V "src" + 1 ;;
               "src$b" ::= V "src$b" ;;
               "src$e" ::= V "src$e") ;;
              "dst" ::= V "dst" + 1 ;;
              "dst$b" ::= V "dst$b" ;;
              "dst$e" ::= V "dst$e"))))) ;;
    WHEN (V "last" !=? 0) ("again" ::= 0)) ;;
  "nbits" ::= BV.cast 8 (V "nbits") ;;
  WHEN (BV.lshr 32 (V "nbits") 3 <? V "past") (
    G "ret_unpack_stream" ::= 1 ;;
    RET) ;;
  WHEN (V "in_used" !=? 0) (
    ("ip" ::= V "ip" + -BV.sub 64 (BV.lshr 32 (V "nbits") 3) (V "past") ;;
     "ip$b" ::= V "ip$b" ;;
     "ip$e" ::= V "ip$e") ;;
    "$v" ::= V "ip" - V "in" ;;
    "$a" ::= V "in_used" + 0 ;;
    ASSERT (V "in_used$b" <=? V "in_used" + 0 &&? V "in_used" + 0 + 8 <=? V "in_used$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  IF (V "out_used" !=? 0) (
    "$v" ::= V "op" - V "out" ;;
    "$a" ::= V "out_used" + 0 ;;
    ASSERT (V "out_used$b" <=? V "out_used" + 0 &&? V "out_used" + 0 + 8 <=? V "out_used$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) (
    WHEN (V "op" !=? V "olim") (
      G "ret_unpack_stream" ::= 2 ;;
      RET)) ;;
  G "ret_unpack_stream" ::= 0 ;;
  RET

def fill_hdr_tableBody : Cmd :=
  ("$a" ::= V "dec" + 460 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "t" ::= V "$a" ;;
   "t$b" ::= V "$a" ;;
   "t$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "dec" + 0 ;;
   "$v" ::= 19 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "l" ::= V "$a" ;;
   "l$b" ::= V "$a" ;;
   "l$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "dec" + 10976 ;;
   "$v" ::= 576 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "o" ::= V "$a" ;;
   "o$b" ::= V "$a" ;;
   "o$e" ::= V "$a" + V "$v") ;;
  CALL "fill_code_table" [(V "t" + 0 : Expr), (V "t$b" : Expr), (V "t$e" : Expr), (V "l" + 0 : Expr), (V "l$b" : Expr), (V "l$e" : Expr), (19 : Expr), (G "g_res_hdr" + 0 : Expr), (G "g_res_hdr$b" : Expr), (G "g_res_hdr$e" : Expr), (7 : Expr), (7 : Expr), (V "o" + 0 : Expr), (V "o$b" : Expr), (V "o$e" : Expr), (0 : Expr), (0 : Expr), (0 : Expr)] ;;
  G "ret_fill_hdr_table" ::= G "ret_fill_code_table" ;;
  RET

def fill_sym_tableBody : Cmd :=
  ("$a" ::= V "dec" + 0 ;;
   "$v" ::= 9368 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "t" ::= V "$a" ;;
   "t$b" ::= V "$a" ;;
   "t$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "dec" + 0 ;;
   "$v" ::= 457 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "l" ::= V "$a" ;;
   "l$b" ::= V "$a" ;;
   "l$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "dec" + 10976 ;;
   "$v" ::= 576 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "o" ::= V "$a" ;;
   "o$b" ::= V "$a" ;;
   "o$e" ::= V "$a" + V "$v") ;;
  ("w" ::= V "dec" + 11556 ;;
   "w$b" ::= V "dec$b" ;;
   "w$e" ::= V "dec$e") ;;
  CALL "fill_code_table" [(V "t" + 0 : Expr), (V "t$b" : Expr), (V "t$e" : Expr), (V "l" + 0 : Expr), (V "l$b" : Expr), (V "l$e" : Expr), (V "nsym" : Expr), (G "g_res_sym" + 0 : Expr), (G "g_res_sym$b" : Expr), (G "g_res_sym$e" : Expr), (11 : Expr), (15 : Expr), (V "o" + 0 : Expr), (V "o$b" : Expr), (V "o$e" : Expr), (V "w" + 0 : Expr), (V "w$b" : Expr), (V "w$e" : Expr)] ;;
  G "ret_fill_sym_table" ::= G "ret_fill_code_table" ;;
  RET

def fill_dist_tableBody : Cmd :=
  ("$a" ::= V "dec" + 9368 ;;
   "$v" ::= 1608 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "t" ::= V "$a" ;;
   "t$b" ::= V "$a" ;;
   "t$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "dec" + 0 ;;
   "$v" ::= 457 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "l" ::= V "$a" ;;
   "l$b" ::= V "$a" ;;
   "l$e" ::= V "$a" + V "$v") ;;
  ("l" ::= V "l" + V "nsym" ;;
   "l$b" ::= V "l$b" ;;
   "l$e" ::= V "l$e") ;;
  ("$a" ::= V "dec" + 10976 ;;
   "$v" ::= 576 ;;
   ASSERT (V "$v" >=? 0 &&? V "dec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "dec$e") ;;
   "o" ::= V "$a" ;;
   "o$b" ::= V "$a" ;;
   "o$e" ::= V "$a" + V "$v") ;;
  CALL "fill_code_table" [(V "t" + 0 : Expr), (V "t$b" : Expr), (V "t$e" : Expr), (V "l" + 0 : Expr), (V "l$b" : Expr), (V "l$e" : Expr), (V "ndist" : Expr), (G "g_res_dist" + 0 : Expr), (G "g_res_dist$b" : Expr), (G "g_res_dist$e" : Expr), (8 : Expr), (15 : Expr), (V "o" + 0 : Expr), (V "o$b" : Expr), (V "o$e" : Expr), (0 : Expr), (0 : Expr), (0 : Expr)] ;;
  G "ret_fill_dist_table" ::= G "ret_fill_code_table" ;;
  RET

def init_res_hdrBody : Cmd :=
  CALL "galloc" [76] ;;
  (G "g_res_hdr" ::= G "ret_galloc" + 0 ;;
   G "g_res_hdr$b" ::= G "ret_galloc$b" ;;
   G "g_res_hdr$e" ::= G "ret_galloc$e") ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 19) (
    ("$v" ::= V "i" * 65536 ;;
     "$a" ::= G "g_res_hdr" + 4 * V "i" ;;
     ASSERT (G "g_res_hdr$b" <=? G "g_res_hdr" + 4 * V "i" &&? G "g_res_hdr" + 4 * V "i" + 4 <=? G "g_res_hdr$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "i" ::= V "i" + 1)

def init_res_symBody : Cmd :=
  CALL "galloc" [1152] ;;
  (G "g_res_sym" ::= G "ret_galloc" + 0 ;;
   G "g_res_sym$b" ::= G "ret_galloc$b" ;;
   G "g_res_sym$e" ::= G "ret_galloc$e") ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 256) (
    ("$v" ::= 2147483648 + V "i" * 65536 ;;
     "$a" ::= G "g_res_sym" + 4 * V "i" ;;
     ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 4 * V "i" &&? G "g_res_sym" + 4 * V "i" + 4 <=? G "g_res_sym$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "i" ::= V "i" + 1) ;;
  ("$v" ::= 40960 ;;
   "$a" ::= G "g_res_sym" + 4 * 256 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 4 * 256 &&? G "g_res_sym" + 4 * 256 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 196608 ;;
   "$a" ::= G "g_res_sym" + 1028 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1028 &&? G "g_res_sym" + 1028 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 262144 ;;
   "$a" ::= G "g_res_sym" + 1032 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1032 &&? G "g_res_sym" + 1032 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 327680 ;;
   "$a" ::= G "g_res_sym" + 1036 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1036 &&? G "g_res_sym" + 1036 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 393216 ;;
   "$a" ::= G "g_res_sym" + 1040 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1040 &&? G "g_res_sym" + 1040 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 458752 ;;
   "$a" ::= G "g_res_sym" + 1044 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1044 &&? G "g_res_sym" + 1044 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 524288 ;;
   "$a" ::= G "g_res_sym" + 1048 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1048 &&? G "g_res_sym" + 1048 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 589824 ;;
   "$a" ::= G "g_res_sym" + 1052 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1052 &&? G "g_res_sym" + 1052 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 655360 ;;
   "$a" ::= G "g_res_sym" + 1056 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1056 &&? G "g_res_sym" + 1056 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 720897 ;;
   "$a" ::= G "g_res_sym" + 1060 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1060 &&? G "g_res_sym" + 1060 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 851969 ;;
   "$a" ::= G "g_res_sym" + 1064 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1064 &&? G "g_res_sym" + 1064 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 983041 ;;
   "$a" ::= G "g_res_sym" + 1068 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1068 &&? G "g_res_sym" + 1068 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1114113 ;;
   "$a" ::= G "g_res_sym" + 1072 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1072 &&? G "g_res_sym" + 1072 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1245186 ;;
   "$a" ::= G "g_res_sym" + 1076 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1076 &&? G "g_res_sym" + 1076 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1507330 ;;
   "$a" ::= G "g_res_sym" + 1080 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1080 &&? G "g_res_sym" + 1080 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1769474 ;;
   "$a" ::= G "g_res_sym" + 1084 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1084 &&? G "g_res_sym" + 1084 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2031618 ;;
   "$a" ::= G "g_res_sym" + 1088 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1088 &&? G "g_res_sym" + 1088 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2293763 ;;
   "$a" ::= G "g_res_sym" + 1092 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1092 &&? G "g_res_sym" + 1092 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2818051 ;;
   "$a" ::= G "g_res_sym" + 1096 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1096 &&? G "g_res_sym" + 1096 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 3342339 ;;
   "$a" ::= G "g_res_sym" + 1100 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1100 &&? G "g_res_sym" + 1100 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 3866627 ;;
   "$a" ::= G "g_res_sym" + 1104 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1104 &&? G "g_res_sym" + 1104 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 4390916 ;;
   "$a" ::= G "g_res_sym" + 1108 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1108 &&? G "g_res_sym" + 1108 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 5439492 ;;
   "$a" ::= G "g_res_sym" + 1112 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1112 &&? G "g_res_sym" + 1112 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 6488068 ;;
   "$a" ::= G "g_res_sym" + 1116 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1116 &&? G "g_res_sym" + 1116 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 7536644 ;;
   "$a" ::= G "g_res_sym" + 1120 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1120 &&? G "g_res_sym" + 1120 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 8585221 ;;
   "$a" ::= G "g_res_sym" + 1124 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1124 &&? G "g_res_sym" + 1124 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 10682373 ;;
   "$a" ::= G "g_res_sym" + 1128 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1128 &&? G "g_res_sym" + 1128 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 12779525 ;;
   "$a" ::= G "g_res_sym" + 1132 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1132 &&? G "g_res_sym" + 1132 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 14876677 ;;
   "$a" ::= G "g_res_sym" + 1136 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1136 &&? G "g_res_sym" + 1136 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 16908288 ;;
   "$a" ::= G "g_res_sym" + 1140 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1140 &&? G "g_res_sym" + 1140 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 16908288 ;;
   "$a" ::= G "g_res_sym" + 1144 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1144 &&? G "g_res_sym" + 1144 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 16908288 ;;
   "$a" ::= G "g_res_sym" + 1148 ;;
   ASSERT (G "g_res_sym$b" <=? G "g_res_sym" + 1148 &&? G "g_res_sym" + 1148 + 4 <=? G "g_res_sym$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  SKIP

def init_res_distBody : Cmd :=
  CALL "galloc" [128] ;;
  (G "g_res_dist" ::= G "ret_galloc" + 0 ;;
   G "g_res_dist$b" ::= G "ret_galloc$b" ;;
   G "g_res_dist$e" ::= G "ret_galloc$e") ;;
  ("$v" ::= 65536 ;;
   "$a" ::= G "g_res_dist" + 0 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 0 &&? G "g_res_dist" + 0 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 131072 ;;
   "$a" ::= G "g_res_dist" + 4 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 4 &&? G "g_res_dist" + 4 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 196608 ;;
   "$a" ::= G "g_res_dist" + 8 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 8 &&? G "g_res_dist" + 8 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 262144 ;;
   "$a" ::= G "g_res_dist" + 12 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 12 &&? G "g_res_dist" + 12 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 327681 ;;
   "$a" ::= G "g_res_dist" + 16 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 16 &&? G "g_res_dist" + 16 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 458753 ;;
   "$a" ::= G "g_res_dist" + 20 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 20 &&? G "g_res_dist" + 20 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 589826 ;;
   "$a" ::= G "g_res_dist" + 24 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 24 &&? G "g_res_dist" + 24 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 851970 ;;
   "$a" ::= G "g_res_dist" + 28 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 28 &&? G "g_res_dist" + 28 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1114115 ;;
   "$a" ::= G "g_res_dist" + 32 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 32 &&? G "g_res_dist" + 32 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1638403 ;;
   "$a" ::= G "g_res_dist" + 36 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 36 &&? G "g_res_dist" + 36 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2162692 ;;
   "$a" ::= G "g_res_dist" + 40 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 40 &&? G "g_res_dist" + 40 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 3211268 ;;
   "$a" ::= G "g_res_dist" + 44 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 44 &&? G "g_res_dist" + 44 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 4259845 ;;
   "$a" ::= G "g_res_dist" + 48 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 48 &&? G "g_res_dist" + 48 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 6356997 ;;
   "$a" ::= G "g_res_dist" + 52 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 52 &&? G "g_res_dist" + 52 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 8454150 ;;
   "$a" ::= G "g_res_dist" + 56 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 56 &&? G "g_res_dist" + 56 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 12648454 ;;
   "$a" ::= G "g_res_dist" + 60 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 60 &&? G "g_res_dist" + 60 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 16842759 ;;
   "$a" ::= G "g_res_dist" + 64 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 64 &&? G "g_res_dist" + 64 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 25231367 ;;
   "$a" ::= G "g_res_dist" + 68 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 68 &&? G "g_res_dist" + 68 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 33619976 ;;
   "$a" ::= G "g_res_dist" + 72 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 72 &&? G "g_res_dist" + 72 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 50397192 ;;
   "$a" ::= G "g_res_dist" + 76 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 76 &&? G "g_res_dist" + 76 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 67174409 ;;
   "$a" ::= G "g_res_dist" + 80 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 80 &&? G "g_res_dist" + 80 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 100728841 ;;
   "$a" ::= G "g_res_dist" + 84 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 84 &&? G "g_res_dist" + 84 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 134283274 ;;
   "$a" ::= G "g_res_dist" + 88 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 88 &&? G "g_res_dist" + 88 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 201392138 ;;
   "$a" ::= G "g_res_dist" + 92 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 92 &&? G "g_res_dist" + 92 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 268501003 ;;
   "$a" ::= G "g_res_dist" + 96 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 96 &&? G "g_res_dist" + 96 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 402718731 ;;
   "$a" ::= G "g_res_dist" + 100 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 100 &&? G "g_res_dist" + 100 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 536936460 ;;
   "$a" ::= G "g_res_dist" + 104 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 104 &&? G "g_res_dist" + 104 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 805371916 ;;
   "$a" ::= G "g_res_dist" + 108 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 108 &&? G "g_res_dist" + 108 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1073807373 ;;
   "$a" ::= G "g_res_dist" + 112 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 112 &&? G "g_res_dist" + 112 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1610678285 ;;
   "$a" ::= G "g_res_dist" + 116 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 116 &&? G "g_res_dist" + 116 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1610678285 ;;
   "$a" ::= G "g_res_dist" + 120 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 120 &&? G "g_res_dist" + 120 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1610678285 ;;
   "$a" ::= G "g_res_dist" + 124 ;;
   ASSERT (G "g_res_dist$b" <=? G "g_res_dist" + 124 &&? G "g_res_dist" + 124 + 4 <=? G "g_res_dist$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  SKIP

def init_hdr_permBody : Cmd :=
  CALL "galloc" [19] ;;
  (G "g_hdr_perm" ::= G "ret_galloc" + 0 ;;
   G "g_hdr_perm$b" ::= G "ret_galloc$b" ;;
   G "g_hdr_perm$e" ::= G "ret_galloc$e") ;;
  ("$v" ::= 16 ;;
   "$a" ::= G "g_hdr_perm" + 0 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 0 &&? G "g_hdr_perm" + 0 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 17 ;;
   "$a" ::= G "g_hdr_perm" + 1 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 1 &&? G "g_hdr_perm" + 1 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 18 ;;
   "$a" ::= G "g_hdr_perm" + 2 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 2 &&? G "g_hdr_perm" + 2 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= G "g_hdr_perm" + 3 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 3 &&? G "g_hdr_perm" + 3 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 8 ;;
   "$a" ::= G "g_hdr_perm" + 4 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 4 &&? G "g_hdr_perm" + 4 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 7 ;;
   "$a" ::= G "g_hdr_perm" + 5 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 5 &&? G "g_hdr_perm" + 5 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 9 ;;
   "$a" ::= G "g_hdr_perm" + 6 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 6 &&? G "g_hdr_perm" + 6 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 6 ;;
   "$a" ::= G "g_hdr_perm" + 7 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 7 &&? G "g_hdr_perm" + 7 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 10 ;;
   "$a" ::= G "g_hdr_perm" + 8 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 8 &&? G "g_hdr_perm" + 8 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 5 ;;
   "$a" ::= G "g_hdr_perm" + 9 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 9 &&? G "g_hdr_perm" + 9 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 11 ;;
   "$a" ::= G "g_hdr_perm" + 10 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 10 &&? G "g_hdr_perm" + 10 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 4 ;;
   "$a" ::= G "g_hdr_perm" + 11 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 11 &&? G "g_hdr_perm" + 11 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 12 ;;
   "$a" ::= G "g_hdr_perm" + 12 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 12 &&? G "g_hdr_perm" + 12 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 3 ;;
   "$a" ::= G "g_hdr_perm" + 13 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 13 &&? G "g_hdr_perm" + 13 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 13 ;;
   "$a" ::= G "g_hdr_perm" + 14 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 14 &&? G "g_hdr_perm" + 14 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= G "g_hdr_perm" + 15 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 15 &&? G "g_hdr_perm" + 15 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 14 ;;
   "$a" ::= G "g_hdr_perm" + 16 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 16 &&? G "g_hdr_perm" + 16 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= G "g_hdr_perm" + 17 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 17 &&? G "g_hdr_perm" + 17 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 15 ;;
   "$a" ::= G "g_hdr_perm" + 18 ;;
   ASSERT (G "g_hdr_perm$b" <=? G "g_hdr_perm" + 18 &&? G "g_hdr_perm" + 18 + 1 <=? G "g_hdr_perm$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  SKIP

def fill_code_tableBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [64] ;;
   ("counts" ::= G "ret_alloca" + 0 ;;
    "counts$b" ::= G "ret_alloca$b" ;;
    "counts$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [64] ;;
   ("starts" ::= G "ret_alloca" + 0 ;;
    "starts$b" ::= G "ret_alloca$b" ;;
    "starts$e" ::= G "ret_alloca$e") ;;
   "len" ::= 0 ;;
   WHILE (V "len" <=? V "top_len") (
     ("$v" ::= 0 ;;
      "$a" ::= V "counts" + 4 * V "len" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     "len" ::= BV.add 32 (V "len") 1) ;;
   "sym" ::= 0 ;;
   WHILE (V "sym" <? V "nsyms") (
     ("$a" ::= V "lns" + V "sym" ;;
      ASSERT (V "lns$b" <=? V "lns" + V "sym" &&? V "lns" + V "sym" + 1 <=? V "lns$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "counts" + 4 * V "x" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "x" &&? V "counts" + 4 * V "x" + 4 <=? V "counts$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= BV.add 32 (V "y") 1 ;;
      "$a" ::= V "counts" + 4 * V "x" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "x" &&? V "counts" + 4 * V "x" + 4 <=? V "counts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     "sym" ::= BV.add 32 (V "sym") 1) ;;
   ("go" ::= 0 ;;
    WHEN (V "top_len" >? 1) (
      ("$a" ::= V "counts" + 4 * V "top_len" ;;
       ASSERT (V "counts$b" <=? V "counts" + 4 * V "top_len" &&? V "counts" + 4 * V "top_len" + 4 <=? V "counts$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "y" ==? 0) ("go" ::= 1))) ;;
   WHILE (V "go" ==? 1) (
     "top_len" ::= BV.sub 32 (V "top_len") 1 ;;
     "go" ::= 0 ;;
     WHEN (V "top_len" >? 1) (
       ("$a" ::= V "counts" + 4 * V "top_len" ;;
        ASSERT (V "counts$b" <=? V "counts" + 4 * V "top_len" &&? V "counts" + 4 * V "top_len" + 4 <=? V "counts$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "y" ==? 0) ("go" ::= 1))) ;;
   WHEN (V "tbits_out" !=? 0) (
     WHEN (V "top_len" <? V "tbits") ("tbits" ::= V "top_len") ;;
     "$v" ::= V "tbits" ;;
     "$a" ::= V "tbits_out" + 0 ;;
     ASSERT (V "tbits_out$b" <=? V "tbits_out" + 0 &&? V "tbits_out" + 0 + 4 <=? V "tbits_out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "starts" + 0 ;;
    ASSERT (V "starts$b" <=? V "starts" + 0 &&? V "starts" + 0 + 4 <=? V "starts$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$a" ::= V "counts" + 0 ;;
    ASSERT (V "counts$b" <=? V "counts" + 0 &&? V "counts" + 0 + 4 <=? V "counts$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$v" ::= V "y" ;;
    "$a" ::= V "starts" + 4 ;;
    ASSERT (V "starts$b" <=? V "starts" + 4 &&? V "starts" + 4 + 4 <=? V "starts$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   "used" ::= 0 ;;
   "len" ::= 1 ;;
   WHILE (V "len" <? V "top_len") (
     ("$a" ::= V "starts" + 4 * V "len" ;;
      ASSERT (V "starts$b" <=? V "starts" + 4 * V "len" &&? V "starts" + 4 * V "len" + 4 <=? V "starts$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$a" ::= V "counts" + 4 * V "len" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
      "z" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= BV.add 32 (V "y") (V "z") ;;
      "$a" ::= V "starts" + 4 * (V "len" + 1) ;;
      ASSERT (V "starts$b" <=? V "starts" + 4 * (V "len" + 1) &&? V "starts" + 4 * (V "len" + 1) + 4 <=? V "starts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$a" ::= V "counts" + 4 * V "len" ;;
      ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
      "z" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "used" ::= BV.add 32 (BV.shl 32 (V "used") 1) (V "z") ;;
     "len" ::= BV.add 32 (V "len") 1) ;;
   ("$a" ::= V "counts" + 4 * V "len" ;;
    ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
    "z" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "used" ::= BV.add 32 (BV.shl 32 (V "used") 1) (V "z") ;;
   "sym" ::= 0 ;;
   WHILE (V "sym" <? V "nsyms") (
     ("$a" ::= V "lns" + V "sym" ;;
      ASSERT (V "lns$b" <=? V "lns" + V "sym" &&? V "lns" + V "sym" + 1 <=? V "lns$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "starts" + 4 * V "x" ;;
      ASSERT (V "starts$b" <=? V "starts" + 4 * V "x" &&? V "starts" + 4 * V "x" + 4 <=? V "starts$e") ;;
      "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= BV.add 32 (V "y") 1 ;;
      "$a" ::= V "starts" + 4 * V "x" ;;
      ASSERT (V "starts$b" <=? V "starts" + 4 * V "x" &&? V "starts" + 4 * V "x" + 4 <=? V "starts$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$v" ::= V "sym" ;;
      "$a" ::= V "srt" + 2 * V "y" ;;
      ASSERT (V "srt$b" <=? V "srt" + 2 * V "y" &&? V "srt" + 2 * V "y" + 2 <=? V "srt$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      SKIP) ;;
     "sym" ::= BV.add 32 (V "sym") 1) ;;
   ("$a" ::= V "starts" + 0 ;;
    ASSERT (V "starts$b" <=? V "starts" + 0 &&? V "starts" + 0 + 4 <=? V "starts$e") ;;
    "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("srt" ::= V "srt" + 2 * V "y" ;;
    "srt$b" ::= V "srt$b" ;;
    "srt$e" ::= V "srt$e") ;;
   WHEN (BV.shl 32 1 (V "top_len") <? V "used") (
     G "ret_fill_code_table" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "used" <? BV.shl 32 1 (V "top_len")) (
     IF (V "used" ==? 0) (
       "sym" ::= 0) (
       "bad" ::= 0 ;;
       IF (V "used" !=? BV.shl 32 1 (BV.sub 32 (V "top_len") 1)) (
         "bad" ::= 1) (
         ("$a" ::= V "counts" + 4 ;;
          ASSERT (V "counts$b" <=? V "counts" + 4 &&? V "counts" + 4 + 4 <=? V "counts$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "y" !=? 1) ("bad" ::= 1)) ;;
       WHEN (V "bad" ==? 1) (
         G "ret_fill_code_table" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       "$a" ::= V "srt" + 0 ;;
       ASSERT (V "srt$b" <=? V "srt" + 0 &&? V "srt" + 0 + 2 <=? V "srt$e") ;;
       "sym" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     (("$a" ::= V "res" + 4 * V "sym" ;;
       ASSERT (V "res$b" <=? V "res" + 4 * V "sym" &&? V "res" + 4 * V "sym" + 4 <=? V "res$e") ;;
       "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "entry" ::= BV.add 32 (BV.add 32 (V "entry") (BV.shl 32 1 8)) 1) ;;
     "i" ::= 0 ;;
     WHILE (V "i" <? BV.shl 32 1 (V "tbits")) (
       ("$v" ::= V "entry" ;;
        "$a" ::= V "tbl" + 4 * V "i" ;;
        ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "i" &&? V "tbl" + 4 * V "i" + 4 <=? V "tbl$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       "i" ::= BV.add 32 (V "i") 1) ;;
     G "ret_fill_code_table" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "cw" ::= 0 ;;
   "len" ::= 1 ;;
   ("$a" ::= V "counts" + 4 * V "len" ;;
    ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
    "count" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHILE (V "count" ==? 0) (
     "len" ::= BV.add 32 (V "len") 1 ;;
     "$a" ::= V "counts" + 4 * V "len" ;;
     ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
     "count" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "end" ::= BV.shl 32 1 (V "len") ;;
   WHILE (V "len" <=? V "tbits") (
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       ("$a" ::= V "srt" + 0 ;;
        ASSERT (V "srt$b" <=? V "srt" + 0 &&? V "srt" + 0 + 2 <=? V "srt$e") ;;
        "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       ("srt" ::= V "srt" + 2 ;;
        "srt$b" ::= V "srt$b" ;;
        "srt$e" ::= V "srt$e") ;;
       (("$a" ::= V "res" + 4 * V "s" ;;
         ASSERT (V "res$b" <=? V "res" + 4 * V "s" &&? V "res" + 4 * V "s" + 4 <=? V "res$e") ;;
         "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "entry" ::= BV.add 32 (BV.add 32 (V "entry") (BV.shl 32 (V "len") 8)) (V "len")) ;;
       ("$v" ::= V "entry" ;;
        "$a" ::= V "tbl" + 4 * V "cw" ;;
        ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "cw" &&? V "tbl" + 4 * V "cw" + 4 <=? V "tbl$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       WHEN (V "cw" ==? BV.sub 32 (V "end") 1) (
         WHILE (V "len" <? V "tbits") (
           (CALL "memcpy" [V "tbl" + 4 * V "end", V "tbl$b", V "tbl$e", V "tbl" + 0, V "tbl$b", V "tbl$e", BV.mul 64 (V "end") 4] ;;
            "end" ::= BV.shl 32 (V "end") 1) ;;
           "len" ::= BV.add 32 (V "len") 1) ;;
         G "ret_fill_code_table" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       (CALL "top_bit" [BV.xor 32 (V "cw") (BV.sub 32 (V "end") 1)] ;;
        "bit" ::= BV.shl 32 1 (G "ret_top_bit") ;;
        "cw" ::= BV.band 32 (V "cw") (BV.sub 32 (V "bit") 1) ;;
        "cw" ::= BV.bor 32 (V "cw") (V "bit")) ;;
       "count" ::= BV.sub 32 (V "count") 1 ;;
       WHEN (V "count" ==? 0) ("go" ::= 0)) ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       "len" ::= BV.add 32 (V "len") 1 ;;
       WHEN (V "len" <=? V "tbits") (
         CALL "memcpy" [V "tbl" + 4 * V "end", V "tbl$b", V "tbl$e", V "tbl" + 0, V "tbl$b", V "tbl$e", BV.mul 64 (V "end") 4] ;;
         "end" ::= BV.shl 32 (V "end") 1) ;;
       ("$a" ::= V "counts" + 4 * V "len" ;;
        ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
        "count" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "count" !=? 0) ("go" ::= 0))) ;;
   "end" ::= BV.shl 32 1 (V "tbits") ;;
   "pfx" ::= 4294967295 ;;
   "sub_at" ::= 0 ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     WHEN (BV.band 32 (V "cw") (BV.sub 32 (BV.shl 32 1 (V "tbits")) 1) !=? V "pfx") (
       "pfx" ::= BV.band 32 (V "cw") (BV.sub 32 (BV.shl 32 1 (V "tbits")) 1) ;;
       "sub_at" ::= V "end" ;;
       "sub_bits" ::= BV.sub 32 (V "len") (V "tbits") ;;
       "used" ::= V "count" ;;
       WHILE (V "used" <? BV.shl 32 1 (V "sub_bits")) (
         "sub_bits" ::= BV.add 32 (V "sub_bits") 1 ;;
         ("$a" ::= V "counts" + 4 * BV.add 32 (V "tbits") (V "sub_bits") ;;
          ASSERT (V "counts$b" <=? V "counts" + 4 * BV.add 32 (V "tbits") (V "sub_bits") &&? V "counts" + 4 * BV.add 32 (V "tbits") (V "sub_bits") + 4 <=? V "counts$e") ;;
          "z" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         "used" ::= BV.add 32 (BV.shl 32 (V "used") 1) (V "z")) ;;
       "end" ::= BV.add 32 (V "sub_at") (BV.shl 32 1 (V "sub_bits")) ;;
       "$v" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (V "sub_at") 16) 49152) (BV.shl 32 (V "sub_bits") 8)) (V "tbits") ;;
       "$a" ::= V "tbl" + 4 * V "pfx" ;;
       ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "pfx" &&? V "tbl" + 4 * V "pfx" + 4 <=? V "tbl$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
     ("$a" ::= V "srt" + 0 ;;
      ASSERT (V "srt$b" <=? V "srt" + 0 &&? V "srt" + 0 + 2 <=? V "srt$e") ;;
      "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("srt" ::= V "srt" + 2 ;;
      "srt$b" ::= V "srt$b" ;;
      "srt$e" ::= V "srt$e") ;;
     (("$a" ::= V "res" + 4 * V "s" ;;
       ASSERT (V "res$b" <=? V "res" + 4 * V "s" &&? V "res" + 4 * V "s" + 4 <=? V "res$e") ;;
       "entry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      "entry" ::= BV.add 32 (BV.add 32 (V "entry") (BV.shl 32 (BV.sub 32 (V "len") (V "tbits")) 8)) (BV.sub 32 (V "len") (V "tbits"))) ;;
     "i" ::= BV.add 32 (V "sub_at") (BV.lshr 32 (V "cw") (V "tbits")) ;;
     "step" ::= BV.shl 32 1 (BV.sub 32 (V "len") (V "tbits")) ;;
     ("$v" ::= V "entry" ;;
      "$a" ::= V "tbl" + 4 * V "i" ;;
      ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "i" &&? V "tbl" + 4 * V "i" + 4 <=? V "tbl$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     "i" ::= BV.add 32 (V "i") (V "step") ;;
     WHILE (V "i" <? V "end") (
       ("$v" ::= V "entry" ;;
        "$a" ::= V "tbl" + 4 * V "i" ;;
        ASSERT (V "tbl$b" <=? V "tbl" + 4 * V "i" &&? V "tbl" + 4 * V "i" + 4 <=? V "tbl$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       "i" ::= BV.add 32 (V "i") (V "step")) ;;
     WHEN (V "cw" ==? BV.sub 32 (BV.shl 32 1 (V "len")) 1) (
       G "ret_fill_code_table" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     (CALL "top_bit" [BV.xor 32 (V "cw") (BV.sub 32 (BV.shl 32 1 (V "len")) 1)] ;;
      "bit" ::= BV.shl 32 1 (G "ret_top_bit") ;;
      "cw" ::= BV.band 32 (V "cw") (BV.sub 32 (V "bit") 1) ;;
      "cw" ::= BV.bor 32 (V "cw") (V "bit")) ;;
     "count" ::= BV.sub 32 (V "count") 1 ;;
     WHILE (V "count" ==? 0) (
       "len" ::= BV.add 32 (V "len") 1 ;;
       "$a" ::= V "counts" + 4 * V "len" ;;
       ASSERT (V "counts$b" <=? V "counts" + 4 * V "len" &&? V "counts" + 4 * V "len" + 4 <=? V "counts$e") ;;
       "count" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))))) ;;
  G "stk_top" ::= V "$sp"

def top_bitBody : Cmd :=
  "i" ::= 0 ;;
  "v" ::= BV.lshr 32 (V "v") 1 ;;
  WHILE (V "v" !=? 0) (
    "i" ::= BV.add 32 (V "i") 1 ;;
    "v" ::= BV.lshr 32 (V "v") 1) ;;
  G "ret_top_bit" ::= V "i" ;;
  RET

/-- Whole-buffer decompression of a bit-packed block stream into an output buffer
of at most 255 bytes, with the consumed and produced byte counts returned:
`harness true` over `unpackStream`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_fill_code_table" : GVar), ("ret_top_bit" : GVar), ("g_res_hdr" : GVar), ("g_res_hdr$b" : GVar), ("g_res_hdr$e" : GVar), ("g_res_sym" : GVar), ("g_res_sym$b" : GVar), ("g_res_sym$e" : GVar), ("g_res_dist" : GVar), ("g_res_dist$b" : GVar), ("g_res_dist$e" : GVar), ("ret_unpack_stream" : GVar), ("ret_fill_hdr_table" : GVar), ("ret_fill_sym_table" : GVar), ("ret_fill_dist_table" : GVar), ("h_short" : GVar), ("h_cap" : GVar), ("g_hdr_perm" : GVar), ("g_hdr_perm$b" : GVar), ("g_hdr_perm$e" : GVar), ("h_dec" : GVar), ("h_dec$b" : GVar), ("h_dec$e" : GVar), ("h_src" : GVar), ("h_src$b" : GVar), ("h_src$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_in_used" : GVar), ("h_in_used$b" : GVar), ("h_in_used$e" : GVar), ("h_out_used" : GVar), ("h_out_used$b" : GVar), ("h_out_used$e" : GVar)]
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
    (("unpack_stream", proc [("dec" : Var), ("dec$b" : Var), ("dec$e" : Var), ("in" : Var), ("in$b" : Var), ("in$e" : Var), ("in_bytes" : Var), ("out" : Var), ("out$b" : Var), ("out$e" : Var), ("out_cap" : Var), ("in_used" : Var), ("in_used$b" : Var), ("in_used$e" : Var), ("out_used" : Var), ("out_used$b" : Var), ("out_used$e" : Var)] [("op" : Var), ("op$b" : Var), ("op$e" : Var), ("olim" : Var), ("olim$b" : Var), ("olim$e" : Var), ("ofl" : Var), ("ofl$b" : Var), ("ofl$e" : Var), ("ip" : Var), ("ip$b" : Var), ("ip$e" : Var), ("ilim" : Var), ("ilim$b" : Var), ("ilim$e" : Var), ("ifl" : Var), ("ifl$b" : Var), ("ifl$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("src" : Var), ("src$b" : Var), ("src$e" : Var), ("dst" : Var), ("dst$b" : Var), ("dst$e" : Var), ("acc" : Var), ("acc0" : Var), ("nbits" : Var), ("past" : Var), ("last" : Var), ("kind" : Var), ("nsym" : Var), ("ndist" : Var), ("nhdr" : Var), ("mask" : Var), ("entry" : Var), ("i" : Var), ("psym" : Var), ("rval" : Var), ("reps" : Var), ("len" : Var), ("inv" : Var), ("length" : Var), ("offset" : Var), ("w" : Var), ("x" : Var), ("c" : Var), ("go" : Var), ("again" : Var), ("huff" : Var), ("build" : Var), ("$a" : Var), ("$v" : Var)] unpack_streamBody) : PName × Proc),
    (("fill_hdr_table", proc ["dec", "dec$b", "dec$e"] ["t", "t$b", "t$e", "l", "l$b", "l$e", "o", "o$b", "o$e", "$a", "$v"] fill_hdr_tableBody) : PName × Proc),
    (("fill_sym_table", proc ["dec", "dec$b", "dec$e", "nsym", "ndist"] ["t", "t$b", "t$e", "l", "l$b", "l$e", "o", "o$b", "o$e", "w", "w$b", "w$e", "$a", "$v"] fill_sym_tableBody) : PName × Proc),
    (("fill_dist_table", proc ["dec", "dec$b", "dec$e", "nsym", "ndist"] ["t", "t$b", "t$e", "l", "l$b", "l$e", "o", "o$b", "o$e", "$a", "$v"] fill_dist_tableBody) : PName × Proc),
    (("init_res_hdr", proc [] ["i", "$a", "$v"] init_res_hdrBody) : PName × Proc),
    (("init_res_sym", proc [] ["i", "$a", "$v"] init_res_symBody) : PName × Proc),
    (("init_res_dist", proc [] ["$a", "$v"] init_res_distBody) : PName × Proc),
    (("init_hdr_perm", proc [] ["$a", "$v"] init_hdr_permBody) : PName × Proc),
    (("fill_code_table", proc [("tbl" : Var), ("tbl$b" : Var), ("tbl$e" : Var), ("lns" : Var), ("lns$b" : Var), ("lns$e" : Var), ("nsyms" : Var), ("res" : Var), ("res$b" : Var), ("res$e" : Var), ("tbits" : Var), ("top_len" : Var), ("srt" : Var), ("srt$b" : Var), ("srt$e" : Var), ("tbits_out" : Var), ("tbits_out$b" : Var), ("tbits_out$e" : Var)] [("counts" : Var), ("counts$b" : Var), ("counts$e" : Var), ("starts" : Var), ("starts$b" : Var), ("starts$e" : Var), ("sym" : Var), ("cw" : Var), ("len" : Var), ("count" : Var), ("used" : Var), ("end" : Var), ("pfx" : Var), ("sub_at" : Var), ("sub_bits" : Var), ("entry" : Var), ("i" : Var), ("step" : Var), ("bit" : Var), ("x" : Var), ("y" : Var), ("z" : Var), ("go" : Var), ("bad" : Var), ("s" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] fill_code_tableBody) : PName × Proc),
    (("top_bit", proc ["v"] ["i", "$a", "$v"] top_bitBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T549
