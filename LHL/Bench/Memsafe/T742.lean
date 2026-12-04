/-
  memsafe benchmark `memsafe_742`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T742Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T742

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
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_tlen" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (G "$n" - 1 <=? G "h_tlen") (G "h_tlen" ::= G "$n" - 1) ;;
    IF (G "$n" <=? 1 + G "h_tlen") (
      G "h_short" ::= 1) (
      CALL "calloc" [1, 256] ;;
      (G "h_name" ::= G "ret_calloc" + 0 ;;
       G "h_name$b" ::= G "ret_calloc$b" ;;
       G "h_name$e" ::= G "ret_calloc$e") ;;
      CALL "memcpy" [G "h_name" + 0, G "h_name$b", G "h_name$e", G "$in" + 1, G "$in$b", G "$in$e", G "h_tlen"] ;;
      ("$v" ::= 0 ;;
       "$a" ::= G "h_name" + G "h_tlen" ;;
       ASSERT (G "h_name$b" <=? G "h_name" + G "h_tlen" &&? G "h_name" + G "h_tlen" + 1 <=? G "h_name$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      CALL "make_chain" [1 + G "h_tlen"] ;;
      (G "h_p" ::= G "ret_make_chain" + 0 ;;
       G "h_p$b" ::= G "ret_make_chain$b" ;;
       G "h_p$e" ::= G "ret_make_chain$e") ;;
      CALL "match_labels" [G "h_name" + 0, G "h_name$b", G "h_name$e", G "h_p" + 0, G "h_p$b", G "h_p$e", 12] ;;
      G "h_r" ::= G "ret_match_labels"))

def match_labelsBody : Cmd :=
  "ro" ::= V "start" ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    CALL "byte_at" [V "p" + 0, V "p$b", V "p$e", V "ro"] ;;
    "n" ::= G "ret_byte_at" ;;
    WHEN (V "n" <? 0 ||? V "ro" ==? 65535) (
      G "ret_match_labels" ::= 65535 ;;
      RET) ;;
    "ro" ::= BV.add 16 (V "ro") 1 ;;
    IF (BV.band 32 (V "n") 192 ==? 192) (
      G "ret_match_labels" ::= 65535 ;;
      RET) (
      WHILE (V "n" >? 0) (
        CALL "byte_at" [V "p" + 0, V "p$b", V "p$e", V "ro"] ;;
        "c" ::= G "ret_byte_at" ;;
        WHEN (V "c" <? 0) (
          G "ret_match_labels" ::= 65535 ;;
          RET) ;;
        (("$a" ::= V "txt" + 0 ;;
          ASSERT (V "txt$b" <=? V "txt" + 0 &&? V "txt" + 0 + 1 <=? V "txt$e") ;;
          "qc" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "qc" >=? 128) ("qc" ::= V "qc" - 256)) ;;
        IF (BV.cast 8 (V "qc") >=? 65 &&? BV.cast 8 (V "qc") <=? 90) (
          "a" ::= V "qc" - 65 + 97) (
          "a" ::= V "qc") ;;
        IF (BV.cast 8 (BV.cast 8 (V "c")) >=? 65 &&? BV.cast 8 (BV.cast 8 (V "c")) <=? 90) (
          "b" ::= BV.cast 8 (V "c") - 65 + 97) (
          "b" ::= BV.cast 8 (V "c")) ;;
        WHEN (V "a" !=? V "b") (
          G "ret_match_labels" ::= 65535 ;;
          RET) ;;
        WHEN (V "ro" ==? 65535) (
          G "ret_match_labels" ::= 65535 ;;
          RET) ;;
        "ro" ::= BV.add 16 (V "ro") 1 ;;
        ("txt" ::= V "txt" + 1 ;;
         "txt$b" ::= V "txt$b" ;;
         "txt$e" ::= V "txt$e") ;;
        "n" ::= V "n" - 1) ;;
      "txt" ::= V "txt" + 1 ;;
      "txt$b" ::= V "txt$b" ;;
      "txt$e" ::= V "txt$e") ;;
    CALL "byte_at" [V "p" + 0, V "p$b", V "p$e", V "ro"] ;;
    "n" ::= G "ret_byte_at" ;;
    WHEN (V "n" <? 0) (
      G "ret_match_labels" ::= 65535 ;;
      RET) ;;
    WHEN (V "n" ==? 0) ("go" ::= 0)) ;;
  WHEN (V "ro" ==? 65535) (
    G "ret_match_labels" ::= 65535 ;;
    RET) ;;
  G "ret_match_labels" ::= BV.cast 16 (V "ro" + 1) ;;
  RET

def seek_segBody : Cmd :=
  "left" ::= V "ofs" ;;
  ("q" ::= V "in" + 0 ;;
   "q$b" ::= V "in$b" ;;
   "q$e" ::= V "in$e") ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "q" ==? 0) (
      "go" ::= 0) (
      ("$a" ::= V "q" + 18 ;;
       ASSERT (V "q$b" <=? V "q" + 18 &&? V "q" + 18 + 2 <=? V "q$e") ;;
       "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (V "l" <=? V "left") (
        ("$a" ::= V "q" + 18 ;;
         ASSERT (V "q$b" <=? V "q" + 18 &&? V "q" + 18 + 2 <=? V "q$e") ;;
         "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        "left" ::= BV.sub 16 (V "left") (V "l") ;;
        "$a" ::= V "q" + 0 ;;
        ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 8 <=? V "q$e") ;;
        "q" ::= A "mem" (V "$a") ;;
        "q$b" ::= A "mbase" (V "$a") ;;
        "q$e" ::= A "mend" (V "$a")) (
        "go" ::= 0))) ;;
  WHEN (V "out" !=? 0) (
    "$v" ::= V "left" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 2 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
  (G "ret_seek_seg" ::= V "q" + 0 ;;
   G "ret_seek_seg$b" ::= V "q$b" ;;
   G "ret_seek_seg$e" ::= V "q$e") ;;
  RET

def seek_seg_rwBody : Cmd :=
  CALL "seek_seg" [V "in" + 0, V "in$b", V "in$e", V "ofs", V "out" + 0, V "out$b", V "out$e"] ;;
  (G "ret_seek_seg_rw" ::= G "ret_seek_seg" + 0 ;;
   G "ret_seek_seg_rw$b" ::= G "ret_seek_seg$b" ;;
   G "ret_seek_seg_rw$e" ::= G "ret_seek_seg$e") ;;
  RET

def byte_atBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [2] ;;
   ("qi" ::= G "ret_alloca" + 0 ;;
    "qi$b" ::= G "ret_alloca$b" ;;
    "qi$e" ::= G "ret_alloca$e") ;;
   CALL "seek_seg" [V "p" + 0, V "p$b", V "p$e", V "ofs", V "qi" + 0, V "qi$b", V "qi$e"] ;;
   ("q" ::= G "ret_seek_seg" + 0 ;;
    "q$b" ::= G "ret_seek_seg$b" ;;
    "q$e" ::= G "ret_seek_seg$e") ;;
   WHEN (V "q" !=? 0) (
     ("$a" ::= V "q" + 18 ;;
      ASSERT (V "q$b" <=? V "q" + 18 &&? V "q" + 18 + 2 <=? V "q$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("$a" ::= V "qi" + 0 ;;
      ASSERT (V "qi$b" <=? V "qi" + 0 &&? V "qi" + 0 + 2 <=? V "qi$e") ;;
      "i" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     WHEN (V "i" <? V "l") (
       ("$a" ::= V "q" + 8 ;;
        ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 8 <=? V "q$e") ;;
        "d" ::= A "mem" (V "$a") ;;
        "d$b" ::= A "mbase" (V "$a") ;;
        "d$e" ::= A "mend" (V "$a")) ;;
       ("$a" ::= V "qi" + 0 ;;
        ASSERT (V "qi$b" <=? V "qi" + 0 &&? V "qi" + 0 + 2 <=? V "qi$e") ;;
        "i" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       ("$a" ::= V "d" + V "i" ;;
        ASSERT (V "d$b" <=? V "d" + V "i" &&? V "d" + V "i" + 1 <=? V "d$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       G "ret_byte_at" ::= V "x" ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   G "ret_byte_at" ::= -1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def gatherBody : Cmd :=
  WHEN (V "buf" ==? 0) (
    G "ret_gather" ::= 0 ;;
    RET) ;;
  WHEN (V "dst" ==? 0) (
    G "ret_gather" ::= 0 ;;
    RET) ;;
  "left" ::= 0 ;;
  "copied" ::= 0 ;;
  ("p" ::= V "buf" + 0 ;;
   "p$b" ::= V "buf$b" ;;
   "p$e" ::= V "buf$e") ;;
  WHILE (V "len" !=? 0 &&? V "p" !=? 0) (
    "skip" ::= 0 ;;
    WHEN (V "ofs" !=? 0) (
      ("$a" ::= V "p" + 18 ;;
       ASSERT (V "p$b" <=? V "p" + 18 &&? V "p" + 18 + 2 <=? V "p$e") ;;
       "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "l" <=? V "ofs") ("skip" ::= 1)) ;;
    IF (V "skip" ==? 1) (
      ("$a" ::= V "p" + 18 ;;
       ASSERT (V "p$b" <=? V "p" + 18 &&? V "p" + 18 + 2 <=? V "p$e") ;;
       "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "ofs" ::= BV.sub 16 (V "ofs") (V "l")) (
      ("$a" ::= V "p" + 18 ;;
       ASSERT (V "p$b" <=? V "p" + 18 &&? V "p" + 18 + 2 <=? V "p$e") ;;
       "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "bcl" ::= BV.sub 16 (V "l") (V "ofs") ;;
      WHEN (V "len" <? V "bcl") ("bcl" ::= V "len") ;;
      ("$a" ::= V "p" + 8 ;;
       ASSERT (V "p$b" <=? V "p" + 8 &&? V "p" + 8 + 8 <=? V "p$e") ;;
       "d" ::= A "mem" (V "$a") ;;
       "d$b" ::= A "mbase" (V "$a") ;;
       "d$e" ::= A "mend" (V "$a")) ;;
      CALL "memcpy" [V "dst" + V "left", V "dst$b", V "dst$e", V "d" + V "ofs", V "d$b", V "d$e", V "bcl"] ;;
      "copied" ::= BV.add 16 (V "copied") (V "bcl") ;;
      "left" ::= BV.add 16 (V "left") (V "bcl") ;;
      "len" ::= BV.sub 16 (V "len") (V "bcl") ;;
      "ofs" ::= 0) ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
  G "ret_gather" ::= V "copied" ;;
  RET

def scatterBody : Cmd :=
  "tot" ::= V "len" ;;
  "copied" ::= 0 ;;
  WHEN (V "buf" ==? 0) (
    G "ret_scatter" ::= -16 ;;
    RET) ;;
  WHEN (V "src" ==? 0) (
    G "ret_scatter" ::= -16 ;;
    RET) ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 2 <=? V "buf$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (V "t" <? V "len") (
    G "ret_scatter" ::= -1 ;;
    RET) ;;
  WHEN (V "buf" ==? 0) (
    G "ret_scatter" ::= -16 ;;
    RET) ;;
  WHEN (V "src" ==? 0) (
    G "ret_scatter" ::= -16 ;;
    RET) ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 2 <=? V "buf$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (V "t" <? V "len") (
    G "ret_scatter" ::= -16 ;;
    RET) ;;
  ("p" ::= V "buf" + 0 ;;
   "p$b" ::= V "buf$b" ;;
   "p$e" ::= V "buf$e") ;;
  WHILE (V "tot" !=? 0) (
    "bcl" ::= V "tot" ;;
    ("$a" ::= V "p" + 18 ;;
     ASSERT (V "p$b" <=? V "p" + 18 &&? V "p" + 18 + 2 <=? V "p$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    WHEN (V "l" <? V "bcl") (
      ("$a" ::= V "p" + 18 ;;
       ASSERT (V "p$b" <=? V "p" + 18 &&? V "p" + 18 + 2 <=? V "p$e") ;;
       "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      "bcl" ::= V "l") ;;
    ("$a" ::= V "p" + 8 ;;
     ASSERT (V "p$b" <=? V "p" + 8 &&? V "p" + 8 + 8 <=? V "p$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    CALL "memcpy" [V "d" + 0, V "d$b", V "d$e", V "src" + V "copied", V "src$b", V "src$e", V "bcl"] ;;
    "tot" ::= BV.sub 64 (V "tot") (V "bcl") ;;
    "copied" ::= BV.add 64 (V "copied") (V "bcl") ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
  G "ret_scatter" ::= 0 ;;
  RET

def scatter_atBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [2] ;;
   ("tofs" ::= G "ret_alloca" + 0 ;;
    "tofs$b" ::= G "ret_alloca$b" ;;
    "tofs$e" ::= G "ret_alloca$e") ;;
   CALL "seek_seg_rw" [V "buf" + 0, V "buf$b", V "buf$e", V "ofs", V "tofs" + 0, V "tofs$b", V "tofs$e"] ;;
   ("q" ::= G "ret_seek_seg_rw" + 0 ;;
    "q$b" ::= G "ret_seek_seg_rw$b" ;;
    "q$e" ::= G "ret_seek_seg_rw$e") ;;
   WHEN (V "q" !=? 0) (
     ("$a" ::= V "q" + 16 ;;
      ASSERT (V "q$b" <=? V "q" + 16 &&? V "q" + 16 + 2 <=? V "q$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     ("$a" ::= V "tofs" + 0 ;;
      ASSERT (V "tofs$b" <=? V "tofs" + 0 &&? V "tofs" + 0 + 2 <=? V "tofs$e") ;;
      "to" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     WHEN (V "to" + V "len" <=? V "t") (
       "rl" ::= V "len" ;;
       ("sp" ::= V "src" + 0 ;;
        "sp$b" ::= V "src$b" ;;
        "sp$e" ::= V "src$e") ;;
       ("$a" ::= V "q" + 18 ;;
        ASSERT (V "q$b" <=? V "q" + 18 &&? V "q" + 18 + 2 <=? V "q$e") ;;
        "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       ("$a" ::= V "tofs" + 0 ;;
        ASSERT (V "tofs$b" <=? V "tofs" + 0 &&? V "tofs" + 0 + 2 <=? V "tofs$e") ;;
        "to" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       IF (V "l" - V "to" <? V "len") (
         "fcl" ::= BV.cast 16 (V "l" - V "to")) (
         "fcl" ::= V "len") ;;
       ("$a" ::= V "q" + 8 ;;
        ASSERT (V "q$b" <=? V "q" + 8 &&? V "q" + 8 + 8 <=? V "q$e") ;;
        "d" ::= A "mem" (V "$a") ;;
        "d$b" ::= A "mbase" (V "$a") ;;
        "d$e" ::= A "mend" (V "$a")) ;;
       ("$a" ::= V "tofs" + 0 ;;
        ASSERT (V "tofs$b" <=? V "tofs" + 0 &&? V "tofs" + 0 + 2 <=? V "tofs$e") ;;
        "to" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       CALL "memcpy" [V "d" + V "to", V "d$b", V "d$e", V "src" + 0, V "src$b", V "src$e", V "fcl"] ;;
       "rl" ::= BV.sub 16 (V "rl") (V "fcl") ;;
       ("sp" ::= V "sp" + V "fcl" ;;
        "sp$b" ::= V "sp$b" ;;
        "sp$e" ::= V "sp$e") ;;
       WHEN (V "rl" >? 0) (
         ("$a" ::= V "q" + 0 ;;
          ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 8 <=? V "q$e") ;;
          "nx" ::= A "mem" (V "$a") ;;
          "nx$b" ::= A "mbase" (V "$a") ;;
          "nx$e" ::= A "mend" (V "$a")) ;;
         CALL "scatter" [V "nx" + 0, V "nx$b", V "nx$e", V "sp" + 0, V "sp$b", V "sp$e", V "rl"] ;;
         G "ret_scatter_at" ::= G "ret_scatter" ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       G "ret_scatter_at" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   G "ret_scatter_at" ::= -1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def make_chainBody : Cmd :=
  ("$a" ::= G "$in" + V "pos" ;;
   ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
   "k" ::= A "mem" (V "$a") + 256 * 0) ;;
  "k" ::= V "k" % 4 + 1 ;;
  "d" ::= V "pos" + 1 + V "k" ;;
  ("first" ::= 0 ;;
   "first$b" ::= 0 ;;
   "first$e" ::= 0) ;;
  ("tail" ::= 0 ;;
   "tail$b" ::= 0 ;;
   "tail$e" ::= 0) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  "total" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    IF (V "pos" + 1 + V "i" <? G "$n") (
      "$a" ::= G "$in" + (V "pos" + 1 + V "i") ;;
      ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1 + V "i") &&? G "$in" + (V "pos" + 1 + V "i") + 1 <=? G "$in$e") ;;
      "want" ::= A "mem" (V "$a") + 256 * 0) (
      "want" ::= 0) ;;
    IF (V "d" <? G "$n") ("rem" ::= G "$n" - V "d") ("rem" ::= 0) ;;
    IF (V "want" <? V "rem") ("len" ::= V "want") ("len" ::= V "rem") ;;
    CALL "malloc" [24] ;;
    ("p" ::= G "ret_malloc" + 0 ;;
     "p$b" ::= G "ret_malloc$b" ;;
     "p$e" ::= G "ret_malloc$e") ;;
    CALL "malloc" [V "len"] ;;
    ("pl" ::= G "ret_malloc" + 0 ;;
     "pl$b" ::= G "ret_malloc$b" ;;
     "pl$e" ::= G "ret_malloc$e") ;;
    WHEN (V "len" !=? 0) (
      CALL "memcpy" [V "pl" + 0, V "pl$b", V "pl$e", G "$in" + V "d", G "$in$b", G "$in$e", V "len"]) ;;
    "d" ::= V "d" + V "len" ;;
    ("$v" ::= V "z" ;;
     "$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 8 <=? V "p$e") ;;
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
    ("$v" ::= V "pl" ;;
     "$a" ::= V "p" + 8 ;;
     ASSERT (V "p$b" <=? V "p" + 8 &&? V "p" + 8 + 8 <=? V "p$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "pl$b" ;;
     "mend"⟦V "$a"⟧ ::= V "pl$e" ;;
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
     "$a" ::= V "p" + 16 ;;
     ASSERT (V "p$b" <=? V "p" + 16 &&? V "p" + 16 + 2 <=? V "p$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= V "len" ;;
     "$a" ::= V "p" + 18 ;;
     ASSERT (V "p$b" <=? V "p" + 18 &&? V "p" + 18 + 2 <=? V "p$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$v" ::= 65 ;;
     "$a" ::= V "p" + 20 ;;
     ASSERT (V "p$b" <=? V "p" + 20 &&? V "p" + 20 + 1 <=? V "p$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "p" + 21 ;;
     ASSERT (V "p$b" <=? V "p" + 21 &&? V "p" + 21 + 1 <=? V "p$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 1 ;;
     "$a" ::= V "p" + 22 ;;
     ASSERT (V "p$b" <=? V "p" + 22 &&? V "p" + 22 + 1 <=? V "p$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "p" + 23 ;;
     ASSERT (V "p$b" <=? V "p" + 23 &&? V "p" + 23 + 1 <=? V "p$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    IF (V "tail" !=? 0) (
      "$v" ::= V "p" ;;
      "$a" ::= V "tail" + 0 ;;
      ASSERT (V "tail$b" <=? V "tail" + 0 &&? V "tail" + 0 + 8 <=? V "tail$e") ;;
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
      SKIP) (
      "first" ::= V "p" + 0 ;;
      "first$b" ::= V "p$b" ;;
      "first$e" ::= V "p$e") ;;
    ("tail" ::= V "p" + 0 ;;
     "tail$b" ::= V "p$b" ;;
     "tail$e" ::= V "p$e") ;;
    "total" ::= V "total" + V "len" ;;
    "i" ::= V "i" + 1) ;;
  ("q" ::= V "first" + 0 ;;
   "q$b" ::= V "first$b" ;;
   "q$e" ::= V "first$e") ;;
  WHILE (V "q" !=? 0) (
    ("$v" ::= V "total" ;;
     "$a" ::= V "q" + 16 ;;
     ASSERT (V "q$b" <=? V "q" + 16 &&? V "q" + 16 + 2 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    ("$a" ::= V "q" + 18 ;;
     ASSERT (V "q$b" <=? V "q" + 18 &&? V "q" + 18 + 2 <=? V "q$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "total" ::= V "total" - V "l" ;;
    "$a" ::= V "q" + 0 ;;
    ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 8 <=? V "q$e") ;;
    "q" ::= A "mem" (V "$a") ;;
    "q$b" ::= A "mbase" (V "$a") ;;
    "q$e" ::= A "mend" (V "$a")) ;;
  (G "ret_make_chain" ::= V "first" + 0 ;;
   G "ret_make_chain$b" ::= V "first$b" ;;
   G "ret_make_chain$e" ::= V "first$e") ;;
  RET

/-- A comparer of a NUL-terminated text with a sequence of length-prefixed
labels, `match_labels(txt, p, start)`, over a chain of segments built from the input. The text lives in a zeroed buffer
of `NAME_SIZE` bytes, as the caller's table entry holds it: `tlen =
min(in[0], n - 1)` bytes `in[1 .. 1 + tlen)` copied in and a NUL stored at
`tlen`; the chain is built from offset `1 + tlen` (`make_chain`), and the
comparison starts at offset 12, as the caller's call does. An input with no
byte left for the chain makes no call.

* From offset `start`, each step reads a length byte `n` through `byte_at`
 (`0xFFFF` past the end or at offset `0xFFFF`). A byte with its two top
 bits set returns `0xFFFF`. Otherwise each of the `n` label bytes, read
 through `byte_at`, is compared with the next text character, both folded
 to lower case (`lowerOf`: the text character is a signed byte, the label
 byte unsigned), and any difference returns `0xFFFF`; after the label the
 text advances past one more character (the separator). Then the next
 length byte is read: 0 ends the sequence. The result is the offset after
 the terminating zero, or `0xFFFF`.
* Each call of `byte_at` takes a 2-byte stack object, never released; the
 harness heap (`HEAP`) covers the largest chain (4 x 255 bytes, at most two
 reads per byte). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_byte_at" : GVar), ("ret_gather" : GVar), ("ret_scatter" : GVar), ("ret_scatter_at" : GVar), ("ret_seek_seg" : GVar), ("ret_seek_seg$b" : GVar), ("ret_seek_seg$e" : GVar), ("ret_seek_seg_rw" : GVar), ("ret_seek_seg_rw$b" : GVar), ("ret_seek_seg_rw$e" : GVar), ("ret_make_chain" : GVar), ("ret_make_chain$b" : GVar), ("ret_make_chain$e" : GVar), ("ret_match_labels" : GVar), ("h_short" : GVar), ("h_tlen" : GVar), ("h_r" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("h_name" : GVar), ("h_name$b" : GVar), ("h_name$e" : GVar)]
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
    (("match_labels", proc ["txt", "txt$b", "txt$e", "p", "p$b", "p$e", "start"] ["ro", "n", "c", "qc", "a", "b", "go", "$a", "$v"] match_labelsBody) : PName × Proc),
    (("seek_seg", proc ["in", "in$b", "in$e", "ofs", "out", "out$b", "out$e"] ["left", "l", "go", "q", "q$b", "q$e", "$a", "$v"] seek_segBody) : PName × Proc),
    (("seek_seg_rw", proc ["in", "in$b", "in$e", "ofs", "out", "out$b", "out$e"] ["$a", "$v"] seek_seg_rwBody) : PName × Proc),
    (("byte_at", proc ["p", "p$b", "p$e", "ofs"] ["l", "i", "x", "q", "q$b", "q$e", "qi", "qi$b", "qi$e", "d", "d$b", "d$e", "$a", "$v", "$sp"] byte_atBody) : PName × Proc),
    (("gather", proc ["buf", "buf$b", "buf$e", "dst", "dst$b", "dst$e", "len", "ofs"] ["left", "bcl", "copied", "l", "skip", "p", "p$b", "p$e", "d", "d$b", "d$e", "$a", "$v"] gatherBody) : PName × Proc),
    (("scatter", proc ["buf", "buf$b", "buf$e", "src", "src$b", "src$e", "len"] ["bcl", "tot", "copied", "t", "l", "p", "p$b", "p$e", "d", "d$b", "d$e", "$a", "$v"] scatterBody) : PName × Proc),
    (("scatter_at", proc ["buf", "buf$b", "buf$e", "src", "src$b", "src$e", "len", "ofs"] [("t" : Var), ("to" : Var), ("l" : Var), ("rl" : Var), ("fcl" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("tofs" : Var), ("tofs$b" : Var), ("tofs$e" : Var), ("sp" : Var), ("sp$b" : Var), ("sp$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("nx" : Var), ("nx$b" : Var), ("nx$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] scatter_atBody) : PName × Proc),
    (("make_chain", proc ["pos"] [("k" : Var), ("d" : Var), ("total" : Var), ("i" : Var), ("want" : Var), ("rem" : Var), ("len" : Var), ("l" : Var), ("first" : Var), ("first$b" : Var), ("first$e" : Var), ("tail" : Var), ("tail$b" : Var), ("tail$e" : Var), ("p" : Var), ("p$b" : Var), ("p$e" : Var), ("pl" : Var), ("pl$b" : Var), ("pl$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("$a" : Var), ("$v" : Var)] make_chainBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `36864` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 36864 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T742
