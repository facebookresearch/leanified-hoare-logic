/-
  memsafe benchmark `memsafe_758`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T758Wf.lean`.

  SPDX-License-Identifier: Apache-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T758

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
     G "h_stage" ::= 1 ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "m" ::= A "mem" (V "$a") + 256 * 0) ;;
     "rel" ::= V "m" % 2 ;;
     (CALL "malloc" [48] ;;
      G "h_b" ::= G "ret_malloc" + 0 ;;
      G "h_b$b" ::= G "ret_malloc$b" ;;
      G "h_b$e" ::= G "ret_malloc$e") ;;
     (CALL "malloc" [48] ;;
      G "h_ch" ::= G "ret_malloc" + 0 ;;
      G "h_ch$b" ::= G "ret_malloc$b" ;;
      G "h_ch$e" ::= G "ret_malloc$e") ;;
     CALL "open_grow" [G "h_b" + 0, G "h_b$b", G "h_b$e", 0] ;;
     IF (V "rel" !=? 0) (
       CALL "add_tagged" [G "h_b" + 0, G "h_b$b", G "h_b$e", G "h_ch" + 0, G "h_ch$b", G "h_ch$e", 13]) (
       CALL "add_tagged" [G "h_b" + 0, G "h_b$b", G "h_b$e", G "h_ch" + 0, G "h_ch$b", G "h_ch$e", 6]) ;;
     G "h_r1" ::= G "ret_add_tagged" ;;
     G "h_r2" ::= 0 ;;
     WHEN (G "h_r1" !=? 0) (
       IF (V "rel" !=? 0) (
         CALL "add_rel_dots" [G "h_ch" + 0, G "h_ch$b", G "h_ch$e", G "$in" + 1, G "$in$b", G "$in$e", G "$n" - 1] ;;
         G "h_r2" ::= G "ret_add_rel_dots") (
         CALL "add_oid_dots" [G "h_ch" + 0, G "h_ch$b", G "h_ch$e", G "$in" + 1, G "$in$b", G "$in$e", G "$n" - 1] ;;
         G "h_r2" ::= G "ret_add_oid_dots")) ;;
     (CALL "alloca" [8] ;;
      G "h_obuf" ::= G "ret_alloca" + 0 ;;
      G "h_obuf$b" ::= G "ret_alloca$b" ;;
      G "h_obuf$e" ::= G "ret_alloca$e") ;;
     (CALL "alloca" [8] ;;
      G "h_lenp" ::= G "ret_alloca" + 0 ;;
      G "h_lenp$b" ::= G "ret_alloca$b" ;;
      G "h_lenp$e" ::= G "ret_alloca$e") ;;
     G "h_f" ::= 0 ;;
     WHEN (G "h_r2" !=? 0) (
       CALL "finish_b" [G "h_b" + 0, G "h_b$b", G "h_b$e", G "h_obuf" + 0, G "h_obuf$b", G "h_obuf$e", G "h_lenp" + 0, G "h_lenp$b", G "h_lenp$e"] ;;
       G "h_f" ::= G "ret_finish_b"))) ;;
  G "stk_top" ::= V "$sp"

def open_growBody : Cmd :=
  CALL "zero_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  CALL "malloc" [V "cap"] ;;
  ("buf" ::= G "ret_malloc" + 0 ;;
   "buf$b" ::= G "ret_malloc$b" ;;
   "buf$e" ::= G "ret_malloc$e") ;;
  WHEN (V "cap" >? 0 &&? V "buf" ==? 0) (
    G "ret_open_grow" ::= 0 ;;
    RET) ;;
  CALL "start_b" [V "b" + 0, V "b$b", V "b$e", V "buf" + 0, V "buf$b", V "buf$e", V "cap", 1] ;;
  G "ret_open_grow" ::= 1 ;;
  RET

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

def add_rel_dotsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
   WHEN (G "ret_flush_b" ==? 0) (
     G "ret_add_rel_dots" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "len" ==? 0) (
     G "ret_add_rel_dots" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "alloca" [16] ;;
    "cs" ::= G "ret_alloca" + 0 ;;
    "cs$b" ::= G "ret_alloca$b" ;;
    "cs$e" ::= G "ret_alloca$e") ;;
   (("$v" ::= V "tx" ;;
     "$a" ::= V "cs" + 0 ;;
     ASSERT (V "cs$b" <=? V "cs" + 0 &&? V "cs" + 0 + 8 <=? V "cs$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "tx$b" ;;
     "mend"⟦V "$a"⟧ ::= V "tx$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= V "len" ;;
    "$a" ::= V "cs" + 8 ;;
    ASSERT (V "cs$b" <=? V "cs" + 8 &&? V "cs" + 8 + 8 <=? V "cs$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   (CALL "alloca" [8] ;;
    "ap" ::= G "ret_alloca" + 0 ;;
    "ap$b" ::= G "ret_alloca$b" ;;
    "ap$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "cs" + 8 ;;
    ASSERT (V "cs$b" <=? V "cs" + 8 &&? V "cs" + 8 + 8 <=? V "cs$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHILE (V "l" >? 0) (
     CALL "dotted" [V "cs" + 0, V "cs$b", V "cs$e", V "ap" + 0, V "ap$b", V "ap$e"] ;;
     WHEN (G "ret_dotted" ==? 0) (
       G "ret_add_rel_dots" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "ap" + 0 ;;
      ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 8 <=? V "ap$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     CALL "add_b128" [V "b" + 0, V "b$b", V "b$e", V "a"] ;;
     WHEN (G "ret_add_b128" ==? 0) (
       G "ret_add_rel_dots" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "$a" ::= V "cs" + 8 ;;
     ASSERT (V "cs$b" <=? V "cs" + 8 &&? V "cs" + 8 + 8 <=? V "cs$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   G "ret_add_rel_dots" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_oid_dotsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
   WHEN (G "ret_flush_b" ==? 0) (
     G "ret_add_oid_dots" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "alloca" [16] ;;
    "cs" ::= G "ret_alloca" + 0 ;;
    "cs$b" ::= G "ret_alloca$b" ;;
    "cs$e" ::= G "ret_alloca$e") ;;
   (("$v" ::= V "tx" ;;
     "$a" ::= V "cs" + 0 ;;
     ASSERT (V "cs$b" <=? V "cs" + 0 &&? V "cs" + 0 + 8 <=? V "cs$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "tx$b" ;;
     "mend"⟦V "$a"⟧ ::= V "tx$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= V "len" ;;
    "$a" ::= V "cs" + 8 ;;
    ASSERT (V "cs$b" <=? V "cs" + 8 &&? V "cs" + 8 + 8 <=? V "cs$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   (CALL "alloca" [8] ;;
    "ap" ::= G "ret_alloca" + 0 ;;
    "ap$b" ::= G "ret_alloca$b" ;;
    "ap$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [8] ;;
    "bp" ::= G "ret_alloca" + 0 ;;
    "bp$b" ::= G "ret_alloca$b" ;;
    "bp$e" ::= G "ret_alloca$e") ;;
   CALL "dotted" [V "cs" + 0, V "cs$b", V "cs$e", V "ap" + 0, V "ap$b", V "ap$e"] ;;
   WHEN (G "ret_dotted" ==? 0) (
     G "ret_add_oid_dots" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "dotted" [V "cs" + 0, V "cs$b", V "cs$e", V "bp" + 0, V "bp$b", V "bp$e"] ;;
   WHEN (G "ret_dotted" ==? 0) (
     G "ret_add_oid_dots" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "ap" + 0 ;;
    ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 8 <=? V "ap$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "a" >? 2) (
     G "ret_add_oid_dots" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "ap" + 0 ;;
    ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 8 <=? V "ap$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "a" <? 2) (
     ("$a" ::= V "bp" + 0 ;;
      ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 8 <=? V "bp$e") ;;
      "bb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "bb" >? 39) (
       G "ret_add_oid_dots" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   ("$a" ::= V "bp" + 0 ;;
    ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 8 <=? V "bp$e") ;;
    "bb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "bb" >? 18446744073709551535) (
     G "ret_add_oid_dots" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "ap" + 0 ;;
    ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 8 <=? V "ap$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "bp" + 0 ;;
    ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 8 <=? V "bp$e") ;;
    "bb" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   CALL "add_b128" [V "b" + 0, V "b$b", V "b$e", BV.add 64 (BV.mul 64 40 (V "a")) (V "bb")] ;;
   WHEN (G "ret_add_b128" ==? 0) (
     G "ret_add_oid_dots" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "cs" + 8 ;;
    ASSERT (V "cs$b" <=? V "cs" + 8 &&? V "cs" + 8 + 8 <=? V "cs$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHILE (V "l" >? 0) (
     CALL "dotted" [V "cs" + 0, V "cs$b", V "cs$e", V "ap" + 0, V "ap$b", V "ap$e"] ;;
     WHEN (G "ret_dotted" ==? 0) (
       G "ret_add_oid_dots" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "ap" + 0 ;;
      ASSERT (V "ap$b" <=? V "ap" + 0 &&? V "ap" + 0 + 8 <=? V "ap$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     CALL "add_b128" [V "b" + 0, V "b$b", V "b$e", V "a"] ;;
     WHEN (G "ret_add_b128" ==? 0) (
       G "ret_add_oid_dots" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "$a" ::= V "cs" + 8 ;;
     ASSERT (V "cs$b" <=? V "cs" + 8 &&? V "cs" + 8 + 8 <=? V "cs$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   G "ret_add_oid_dots" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

def dottedBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "take_dec" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e"] ;;
   WHEN (G "ret_take_dec" ==? 0) (
     G "ret_dotted" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "alloca" [1] ;;
    "dp" ::= G "ret_alloca" + 0 ;;
    "dp$b" ::= G "ret_alloca$b" ;;
    "dp$e" ::= G "ret_alloca$e") ;;
   CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "dp" + 0, V "dp$b", V "dp$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_dotted" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "dp" + 0 ;;
    ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "x" !=? 46) (
     G "ret_dotted" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "s" + 8 ;;
    ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   IF (V "l" >? 0) (
     G "ret_dotted" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     G "ret_dotted" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
  G "stk_top" ::= V "$sp"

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

def take_decBody : Cmd :=
  "v" ::= 0 ;;
  "seen" ::= 0 ;;
  "go" ::= 1 ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHILE (V "go" ==? 1 &&? V "l" !=? 0) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "d" + 0 ;;
     ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "is_dec" [V "c"] ;;
    IF (G "ret_is_dec" ==? 0) (
      "go" ::= 0) (
      CALL "skip_n" [V "s" + 0, V "s$b", V "s$e", 1] ;;
      WHEN (V "v" ==? 0 &&? V "seen" !=? 0 ||? BV.udiv 64 18446744073709551615 10 <? V "v" ||? BV.sub 64 18446744073709551615 (V "c" - 48) <? BV.mul 64 (V "v") 10) (
        G "ret_take_dec" ::= 0 ;;
        RET) ;;
      "v" ::= BV.add 64 (BV.mul 64 (V "v") 10) (V "c" - 48) ;;
      "seen" ::= 1 ;;
      "$a" ::= V "s" + 8 ;;
      ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0))))))))) ;;
  ("$v" ::= V "v" ;;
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
  G "ret_take_dec" ::= V "seen" ;;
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

def is_decBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57) (
    G "ret_is_dec" ::= 1 ;;
    RET) (
    G "ret_is_dec" ::= 0 ;;
    RET)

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

/-- The first input byte selects the mode, the rest is dotted decimal text. A
growing builder (the library code, initial capacity 0) gets an element
(tag 6, or 13 in the relative mode, bit 0 of the mode) whose contents are
the identifier parsed from the text; then it is
finished. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_open_grow" : GVar), ("ret_add_tagged" : GVar), ("ret_add_rel_dots" : GVar), ("ret_add_oid_dots" : GVar), ("ret_finish_b" : GVar), ("ret_zero_b" : GVar), ("ret_start_b" : GVar), ("ret_flush_b" : GVar), ("ret_add_u8" : GVar), ("ret_add_b128" : GVar), ("ret_add_sub" : GVar), ("ret_dotted" : GVar), ("ret_drop_b" : GVar), ("ret_base_of" : GVar), ("ret_base_of$b" : GVar), ("ret_base_of$e" : GVar), ("ret_on_err" : GVar), ("ret_add_b" : GVar), ("ret_add_u" : GVar), ("ret_take_dec" : GVar), ("ret_take_u8" : GVar), ("ret_reserve_b" : GVar), ("ret_add_space" : GVar), ("ret_is_dec" : GVar), ("ret_skip_n" : GVar), ("ret_take_n" : GVar), ("h_stage" : GVar), ("h_r1" : GVar), ("h_r2" : GVar), ("h_f" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar), ("h_ch" : GVar), ("h_ch$b" : GVar), ("h_ch$e" : GVar), ("h_obuf" : GVar), ("h_obuf$b" : GVar), ("h_obuf$e" : GVar), ("h_lenp" : GVar), ("h_lenp$b" : GVar), ("h_lenp$e" : GVar)]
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
    (("main", proc [] ["m", "rel", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("open_grow", proc ["b", "b$b", "b$e", "cap"] ["buf", "buf$b", "buf$e", "$a", "$v"] open_growBody) : PName × Proc),
    (("add_tagged", proc ["b", "b$b", "b$e", "oc", "oc$b", "oc$e", "t"] ["tb", "num", "$a", "$v"] add_taggedBody) : PName × Proc),
    (("add_rel_dots", proc ["b", "b$b", "b$e", "tx", "tx$b", "tx$e", "len"] ["cs", "cs$b", "cs$e", "ap", "ap$b", "ap$e", "a", "l", "$a", "$v", "$sp"] add_rel_dotsBody) : PName × Proc),
    (("add_oid_dots", proc ["b", "b$b", "b$e", "tx", "tx$b", "tx$e", "len"] ["cs", "cs$b", "cs$e", "ap", "ap$b", "ap$e", "bp", "bp$b", "bp$e", "a", "bb", "l", "$a", "$v", "$sp"] add_oid_dotsBody) : PName × Proc),
    (("finish_b", proc ["b", "b$b", "b$e", "od", "od$b", "od$e", "ol", "ol$b", "ol$e"] ["buf", "buf$b", "buf$e", "z", "z$b", "z$e", "x", "l", "$a", "$v"] finish_bBody) : PName × Proc),
    (("zero_b", proc ["b", "b$b", "b$e"] ["$a", "$v"] zero_bBody) : PName × Proc),
    (("start_b", proc ["b", "b$b", "b$e", "buf", "buf$b", "buf$e", "cap", "grow"] ["z", "z$b", "z$e", "x", "$a", "$v"] start_bBody) : PName × Proc),
    (("flush_b", proc ["b", "b$b", "b$e"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("k" : Var), ("k$b" : Var), ("k$e" : Var), ("kb" : Var), ("kb$b" : Var), ("kb$e" : Var), ("buf" : Var), ("buf$b" : Var), ("buf$e" : Var), ("x" : Var), ("start" : Var), ("o" : Var), ("p" : Var), ("len" : Var), ("ll" : Var), ("ilb" : Var), ("eb" : Var), ("i" : Var), ("l" : Var), ("$a" : Var), ("$v" : Var)] flush_bBody) : PName × Proc),
    (("add_u8", proc ["b", "b$b", "b$e", "v"] ["$a", "$v"] add_u8Body) : PName × Proc),
    (("add_b128", proc ["b", "b$b", "b$e", "v"] ["ll", "cp", "i", "x", "$a", "$v"] add_b128Body) : PName × Proc),
    (("add_sub", proc ["b", "b$b", "b$e", "oc", "oc$b", "oc$e", "ll", "wide"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("pp" : Var), ("pp$b" : Var), ("pp$e" : Var), ("pb" : Var), ("pb$b" : Var), ("pb$e" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("off" : Var), ("x" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] add_subBody) : PName × Proc),
    (("dotted", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["dp", "dp$b", "dp$e", "x", "l", "$a", "$v", "$sp"] dottedBody) : PName × Proc),
    (("drop_b", proc ["b", "b$b", "b$e"] ["buf", "buf$b", "buf$e", "z", "z$b", "z$e", "x", "$a", "$v"] drop_bBody) : PName × Proc),
    (("base_of", proc ["b", "b$b", "b$e"] ["q", "q$b", "q$e", "x", "$a", "$v"] base_ofBody) : PName × Proc),
    (("on_err", proc ["b", "b$b", "b$e"] ["s", "s$b", "s$e", "z", "z$b", "z$e", "x", "$a", "$v"] on_errBody) : PName × Proc),
    (("add_b", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "len"] ["l", "$a", "$v"] add_bBody) : PName × Proc),
    (("add_u", proc ["b", "b$b", "b$e", "v", "ll"] ["op", "op$b", "op$e", "o", "o$b", "o$e", "i", "$a", "$v", "$sp"] add_uBody) : PName × Proc),
    (("take_dec", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["d", "d$b", "d$e", "v", "seen", "go", "l", "c", "$a", "$v"] take_decBody) : PName × Proc),
    (("take_u8", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["pp", "pp$b", "pp$e", "d", "d$b", "d$e", "c", "$a", "$v", "$sp"] take_u8Body) : PName × Proc),
    (("reserve_b", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "len"] ["buf", "buf$b", "buf$e", "nb", "nb$b", "nb$e", "q", "q$b", "q$e", "l", "nl", "c", "nc", "x", "$a", "$v"] reserve_bBody) : PName × Proc),
    (("add_space", proc ["b", "b$b", "b$e", "od", "od$b", "od$e", "len"] ["s", "s$b", "s$e", "$a", "$v"] add_spaceBody) : PName × Proc),
    (("is_dec", proc ["c"] ["$a", "$v"] is_decBody) : PName × Proc),
    (("skip_n", proc ["s", "s$b", "s$e", "n"] ["pp", "pp$b", "pp$e", "$a", "$v", "$sp"] skip_nBody) : PName × Proc),
    (("take_n", proc ["s", "s$b", "s$e", "pp", "pp$b", "pp$e", "n"] ["d", "d$b", "d$e", "l", "$a", "$v"] take_nBody) : PName × Proc)]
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
  1 + 17 * σ.gv "$n" + 4096 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T758
