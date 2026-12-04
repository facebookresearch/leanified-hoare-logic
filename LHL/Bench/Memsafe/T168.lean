/-
  memsafe benchmark `memsafe_168`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T168Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T168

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
  WHEN (G "$n" <? 5) (
    G "h_status" ::= 1 ;;
    RET) ;;
  ("$a" ::= G "$in" + 0 ;;
   ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= G "$in" + 1 ;;
   ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "h_nominal" ::= BV.add 64 1 (BV.urem 64 (BV.bor 32 (V "a") (BV.shl 32 (V "b") 8)) 1128) ;;
  ("$a" ::= G "$in" + 2 ;;
   ASSERT (G "$in$b" <=? G "$in" + 2 &&? G "$in" + 2 + 1 <=? G "$in$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= G "$in" + 3 ;;
   ASSERT (G "$in$b" <=? G "$in" + 3 &&? G "$in" + 3 + 1 <=? G "$in$e") ;;
   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "h_allowed" ::= BV.add 64 1 (BV.urem 64 (BV.bor 32 (V "a") (BV.shl 32 (V "b") 8)) (G "h_nominal")) ;;
  (G "h_room" ::= BV.add 64 (G "h_allowed") 376 ;;
   CALL "malloc" [BV.add 64 (BV.mul 64 (BV.mul 64 4 1) (G "h_room")) (BV.mul 64 8 1)] ;;
   (G "h_slots" ::= G "ret_malloc" + 0 ;;
    G "h_slots$b" ::= G "ret_malloc$b" ;;
    G "h_slots$e" ::= G "ret_malloc$e") ;;
   G "h_lut" ::= G "h_slots" + 8 ;;
   G "h_lut$b" ::= G "h_slots$b" ;;
   G "h_lut$e" ::= G "h_slots$e") ;;
  CALL "malloc" [1440] ;;
  (G "h_list_mem" ::= G "ret_malloc" + 0 ;;
   G "h_list_mem$b" ::= G "ret_malloc$b" ;;
   G "h_list_mem$e" ::= G "ret_malloc$e") ;;
  ("$a" ::= G "$in" + 4 ;;
   ASSERT (G "$in$b" <=? G "$in" + 4 &&? G "$in" + 4 + 1 <=? G "$in$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  "nsym" ::= BV.band 32 (V "c") 3 ;;
  "pos" ::= 5 ;;
  CALL "bit_width" [BV.sub 64 (G "h_nominal") 1] ;;
  "w" ::= G "ret_bit_width" ;;
  "i" ::= 0 ;;
  WHILE (V "i" <=? V "nsym") (
    WHEN (G "$n" <? BV.add 64 (V "pos") 2) (
      G "h_status" ::= 1 ;;
      RET) ;;
    ("$a" ::= G "$in" + V "pos" ;;
     ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (V "pos" + 1) ;;
     ASSERT (G "$in$b" <=? G "$in" + (V "pos" + 1) &&? G "$in" + (V "pos" + 1) + 1 <=? G "$in$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    "v" ::= BV.band 32 (BV.bor 32 (V "a") (BV.shl 32 (V "b") 8)) (BV.sub 32 (BV.shl 32 1 (V "w")) 1) ;;
    "pos" ::= BV.add 64 (V "pos") 2 ;;
    WHEN (G "h_allowed" <=? V "v") (
      G "h_status" ::= 4 ;;
      RET) ;;
    ("$v" ::= BV.cast 16 (V "v") ;;
     "$a" ::= G "h_list_mem" + 2 * V "i" ;;
     ASSERT (G "h_list_mem$b" <=? G "h_list_mem" + 2 * V "i" &&? G "h_list_mem" + 2 * V "i" + 2 <=? G "h_list_mem$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     SKIP) ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "nsym") (
    "k" ::= BV.add 64 (V "i") 1 ;;
    WHILE (V "k" <=? V "nsym") (
      ("$a" ::= G "h_list_mem" + 2 * V "i" ;;
       ASSERT (G "h_list_mem$b" <=? G "h_list_mem" + 2 * V "i" &&? G "h_list_mem" + 2 * V "i" + 2 <=? G "h_list_mem$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= G "h_list_mem" + 2 * V "k" ;;
       ASSERT (G "h_list_mem$b" <=? G "h_list_mem" + 2 * V "k" &&? G "h_list_mem" + 2 * V "k" + 2 <=? G "h_list_mem$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      WHEN (V "x" ==? V "y") (
        G "h_status" ::= 5 ;;
        RET) ;;
      "k" ::= BV.add 64 (V "k") 1) ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  WHEN (V "nsym" ==? 3) (
    WHEN (G "$n" <=? V "pos") (
      G "h_status" ::= 1 ;;
      RET) ;;
    ("$a" ::= G "$in" + V "pos" ;;
     ASSERT (G "$in$b" <=? G "$in" + V "pos" &&? G "$in" + V "pos" + 1 <=? G "$in$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "nsym" ::= BV.add 64 (V "nsym") (BV.band 32 (V "c") 1) ;;
    "pos" ::= BV.add 64 (V "pos") 1) ;;
  CALL "build_direct_lookup" [G "h_lut" + 0, G "h_lut$b", G "h_lut$e", 8, G "h_list_mem" + 0, G "h_list_mem$b", G "h_list_mem$e", BV.cast 32 (V "nsym")] ;;
  G "h_count" ::= G "ret_build_direct_lookup" ;;
  G "h_status" ::= 0

def bit_widthBody : Cmd :=
  "r" ::= 0 ;;
  WHILE (V "x" !=? 0) (
    "x" ::= BV.lshr 64 (V "x") 1 ;;
    "r" ::= BV.add 64 (V "r") 1) ;;
  G "ret_bit_width" ::= V "r" ;;
  RET

def build_direct_lookupBody : Cmd :=
  "tsize" ::= 1 ;;
  "goal" ::= BV.shl 32 1 (V "topw") ;;
  IF (V "kind" ==? 0) (
    ("$a" ::= V "vals" + 0 ;;
     ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "$v" ::= BV.cast 8 0 + 65536 * BV.cast 16 (V "a") ;;
    "$a" ::= V "t" + 0 ;;
    ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 4 <=? V "t$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) (
    IF (V "kind" ==? 1) (
      ("$a" ::= V "vals" + 2 ;;
       ASSERT (V "vals$b" <=? V "vals" + 2 &&? V "vals" + 2 + 2 <=? V "vals$e") ;;
       "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      ("$a" ::= V "vals" + 0 ;;
       ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (V "a" <? V "b") (
        ("$a" ::= V "vals" + 0 ;;
         ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "a") ;;
         "$a" ::= V "t" + 0 ;;
         ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 4 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        ("$a" ::= V "vals" + 2 ;;
         ASSERT (V "vals$b" <=? V "vals" + 2 &&? V "vals" + 2 + 2 <=? V "vals$e") ;;
         "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        "$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "b") ;;
        "$a" ::= V "t" + 4 ;;
        ASSERT (V "t$b" <=? V "t" + 4 &&? V "t" + 4 + 4 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) (
        ("$a" ::= V "vals" + 2 ;;
         ASSERT (V "vals$b" <=? V "vals" + 2 &&? V "vals" + 2 + 2 <=? V "vals$e") ;;
         "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "b") ;;
         "$a" ::= V "t" + 0 ;;
         ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 4 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        ("$a" ::= V "vals" + 0 ;;
         ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        "$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "a") ;;
        "$a" ::= V "t" + 4 ;;
        ASSERT (V "t$b" <=? V "t" + 4 &&? V "t" + 4 + 4 <=? V "t$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
      "tsize" ::= 2) (
      IF (V "kind" ==? 2) (
        ("$a" ::= V "vals" + 0 ;;
         ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "a") ;;
         "$a" ::= V "t" + 0 ;;
         ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 4 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        ("$a" ::= V "vals" + 0 ;;
         ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "a") ;;
         "$a" ::= V "t" + 8 ;;
         ASSERT (V "t$b" <=? V "t" + 8 &&? V "t" + 8 + 4 <=? V "t$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        ("$a" ::= V "vals" + 4 ;;
         ASSERT (V "vals$b" <=? V "vals" + 4 &&? V "vals" + 4 + 2 <=? V "vals$e") ;;
         "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        ("$a" ::= V "vals" + 2 ;;
         ASSERT (V "vals$b" <=? V "vals" + 2 &&? V "vals" + 2 + 2 <=? V "vals$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        IF (V "a" <? V "b") (
          ("$a" ::= V "vals" + 2 ;;
           ASSERT (V "vals$b" <=? V "vals" + 2 &&? V "vals" + 2 + 2 <=? V "vals$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "a") ;;
           "$a" ::= V "t" + 4 ;;
           ASSERT (V "t$b" <=? V "t" + 4 &&? V "t" + 4 + 4 <=? V "t$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          ("$a" ::= V "vals" + 4 ;;
           ASSERT (V "vals$b" <=? V "vals" + 4 &&? V "vals" + 4 + 2 <=? V "vals$e") ;;
           "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          "$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "b") ;;
          "$a" ::= V "t" + 12 ;;
          ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) (
          ("$a" ::= V "vals" + 4 ;;
           ASSERT (V "vals$b" <=? V "vals" + 4 &&? V "vals" + 4 + 2 <=? V "vals$e") ;;
           "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "b") ;;
           "$a" ::= V "t" + 4 ;;
           ASSERT (V "t$b" <=? V "t" + 4 &&? V "t" + 4 + 4 <=? V "t$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          ("$a" ::= V "vals" + 2 ;;
           ASSERT (V "vals$b" <=? V "vals" + 2 &&? V "vals" + 2 + 2 <=? V "vals$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          "$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "a") ;;
          "$a" ::= V "t" + 12 ;;
          ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
        "tsize" ::= 4) (
        IF (V "kind" ==? 3) (
          "i" ::= 0 ;;
          WHILE (V "i" <? 3) (
            "k" ::= V "i" + 1 ;;
            WHILE (V "k" <? 4) (
              ("$a" ::= V "vals" + 2 * V "k" ;;
               ASSERT (V "vals$b" <=? V "vals" + 2 * V "k" &&? V "vals" + 2 * V "k" + 2 <=? V "vals$e") ;;
               "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              ("$a" ::= V "vals" + 2 * V "i" ;;
               ASSERT (V "vals$b" <=? V "vals" + 2 * V "i" &&? V "vals" + 2 * V "i" + 2 <=? V "vals$e") ;;
               "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              WHEN (V "a" <? V "b") (
                ("$a" ::= V "vals" + 2 * V "k" ;;
                 ASSERT (V "vals$b" <=? V "vals" + 2 * V "k" &&? V "vals" + 2 * V "k" + 2 <=? V "vals$e") ;;
                 "tmp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                ("$a" ::= V "vals" + 2 * V "i" ;;
                 ASSERT (V "vals$b" <=? V "vals" + 2 * V "i" &&? V "vals" + 2 * V "i" + 2 <=? V "vals$e") ;;
                 "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                ("$v" ::= V "b" ;;
                 "$a" ::= V "vals" + 2 * V "k" ;;
                 ASSERT (V "vals$b" <=? V "vals" + 2 * V "k" &&? V "vals" + 2 * V "k" + 2 <=? V "vals$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                 SKIP) ;;
                "$v" ::= V "tmp" ;;
                "$a" ::= V "vals" + 2 * V "i" ;;
                ASSERT (V "vals$b" <=? V "vals" + 2 * V "i" &&? V "vals" + 2 * V "i" + 2 <=? V "vals$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                SKIP) ;;
              "k" ::= V "k" + 1) ;;
            "i" ::= V "i" + 1) ;;
          ("$a" ::= V "vals" + 0 ;;
           ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "a") ;;
           "$a" ::= V "t" + 0 ;;
           ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 4 <=? V "t$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          ("$a" ::= V "vals" + 2 ;;
           ASSERT (V "vals$b" <=? V "vals" + 2 &&? V "vals" + 2 + 2 <=? V "vals$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "a") ;;
           "$a" ::= V "t" + 8 ;;
           ASSERT (V "t$b" <=? V "t" + 8 &&? V "t" + 8 + 4 <=? V "t$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          ("$a" ::= V "vals" + 4 ;;
           ASSERT (V "vals$b" <=? V "vals" + 4 &&? V "vals" + 4 + 2 <=? V "vals$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "a") ;;
           "$a" ::= V "t" + 4 ;;
           ASSERT (V "t$b" <=? V "t" + 4 &&? V "t" + 4 + 4 <=? V "t$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          ("$a" ::= V "vals" + 6 ;;
           ASSERT (V "vals$b" <=? V "vals" + 6 &&? V "vals" + 6 + 2 <=? V "vals$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          ("$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "a") ;;
           "$a" ::= V "t" + 12 ;;
           ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          "tsize" ::= 4) (
          WHEN (V "kind" ==? 4) (
            ("$a" ::= V "vals" + 6 ;;
             ASSERT (V "vals$b" <=? V "vals" + 6 &&? V "vals" + 6 + 2 <=? V "vals$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$a" ::= V "vals" + 4 ;;
             ASSERT (V "vals$b" <=? V "vals" + 4 &&? V "vals" + 4 + 2 <=? V "vals$e") ;;
             "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            WHEN (V "a" <? V "b") (
              ("$a" ::= V "vals" + 6 ;;
               ASSERT (V "vals$b" <=? V "vals" + 6 &&? V "vals" + 6 + 2 <=? V "vals$e") ;;
               "tmp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              ("$a" ::= V "vals" + 4 ;;
               ASSERT (V "vals$b" <=? V "vals" + 4 &&? V "vals" + 4 + 2 <=? V "vals$e") ;;
               "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              ("$v" ::= V "b" ;;
               "$a" ::= V "vals" + 6 ;;
               ASSERT (V "vals$b" <=? V "vals" + 6 &&? V "vals" + 6 + 2 <=? V "vals$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
               SKIP) ;;
              "$v" ::= V "tmp" ;;
              "$a" ::= V "vals" + 4 ;;
              ASSERT (V "vals$b" <=? V "vals" + 4 &&? V "vals" + 4 + 2 <=? V "vals$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              SKIP) ;;
            ("$a" ::= V "vals" + 0 ;;
             ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "a") ;;
             "$a" ::= V "t" + 0 ;;
             ASSERT (V "t$b" <=? V "t" + 0 &&? V "t" + 0 + 4 <=? V "t$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$a" ::= V "vals" + 2 ;;
             ASSERT (V "vals$b" <=? V "vals" + 2 &&? V "vals" + 2 + 2 <=? V "vals$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "a") ;;
             "$a" ::= V "t" + 4 ;;
             ASSERT (V "t$b" <=? V "t" + 4 &&? V "t" + 4 + 4 <=? V "t$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$a" ::= V "vals" + 0 ;;
             ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "a") ;;
             "$a" ::= V "t" + 8 ;;
             ASSERT (V "t$b" <=? V "t" + 8 &&? V "t" + 8 + 4 <=? V "t$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$a" ::= V "vals" + 4 ;;
             ASSERT (V "vals$b" <=? V "vals" + 4 &&? V "vals" + 4 + 2 <=? V "vals$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= BV.cast 8 3 + 65536 * BV.cast 16 (V "a") ;;
             "$a" ::= V "t" + 12 ;;
             ASSERT (V "t$b" <=? V "t" + 12 &&? V "t" + 12 + 4 <=? V "t$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$a" ::= V "vals" + 0 ;;
             ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "a") ;;
             "$a" ::= V "t" + 16 ;;
             ASSERT (V "t$b" <=? V "t" + 16 &&? V "t" + 16 + 4 <=? V "t$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$a" ::= V "vals" + 2 ;;
             ASSERT (V "vals$b" <=? V "vals" + 2 &&? V "vals" + 2 + 2 <=? V "vals$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= BV.cast 8 2 + 65536 * BV.cast 16 (V "a") ;;
             "$a" ::= V "t" + 20 ;;
             ASSERT (V "t$b" <=? V "t" + 20 &&? V "t" + 20 + 4 <=? V "t$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$a" ::= V "vals" + 0 ;;
             ASSERT (V "vals$b" <=? V "vals" + 0 &&? V "vals" + 0 + 2 <=? V "vals$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= BV.cast 8 1 + 65536 * BV.cast 16 (V "a") ;;
             "$a" ::= V "t" + 24 ;;
             ASSERT (V "t$b" <=? V "t" + 24 &&? V "t" + 24 + 4 <=? V "t$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            ("$a" ::= V "vals" + 6 ;;
             ASSERT (V "vals$b" <=? V "vals" + 6 &&? V "vals" + 6 + 2 <=? V "vals$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$v" ::= BV.cast 8 3 + 65536 * BV.cast 16 (V "a") ;;
             "$a" ::= V "t" + 28 ;;
             ASSERT (V "t$b" <=? V "t" + 28 &&? V "t" + 28 + 4 <=? V "t$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
             "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
             SKIP) ;;
            "tsize" ::= 8))))) ;;
  WHILE (V "tsize" !=? V "goal") (
    CALL "memcpy" [V "t" + 4 * V "tsize", V "t$b", V "t$e", V "t" + 0, V "t$b", V "t$e", BV.mul 64 (V "tsize") 4] ;;
    "tsize" ::= BV.shl 32 (V "tsize") 1) ;;
  G "ret_build_direct_lookup" ::= V "goal" ;;
  RET

/-- The lookup table of a prefix code given by 1 to 4 symbols listed directly
(the library code's entry layout and table allocation).

The harness reads the code as the decoder reads it, input bytes standing for
the bits it would read: bytes 0-1 give the alphabet's nominal size `h_nominal`,
1 + (their little-endian value mod 1128), bytes 2-3 the number of symbols
actually allowed `h_allowed`, 1 + (their value mod `h_nominal`); byte 4's low
2 bits are the number of symbols minus 1; then 2 bytes per symbol, whose
little-endian value keeps as many low bits as `h_nominal - 1` has; with 4
symbols, one more byte whose low bit chooses between lengths (2, 2, 2, 2) and
(1, 2, 3, 3). A symbol at or past `h_allowed`, or listed twice, is rejected.
The table is filled to `2^8` entries. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_status" : GVar), ("h_room" : GVar), ("h_slots" : GVar), ("h_slots$b" : GVar), ("h_slots$e" : GVar), ("h_lut" : GVar), ("h_lut$b" : GVar), ("h_lut$e" : GVar), ("h_nominal" : GVar), ("h_allowed" : GVar), ("h_count" : GVar), ("ret_bit_width" : GVar), ("ret_build_direct_lookup" : GVar), ("h_list_mem" : GVar), ("h_list_mem$b" : GVar), ("h_list_mem$e" : GVar)]
  arrays := [("mem", G "mem_cap" + G "stk_cap"), ("mbase", G "mem_cap" + G "stk_cap"), ("mend", G "mem_cap" + G "stk_cap")]
  procs := [
    ("malloc", proc ["sz"] ["$a", "$v"] mallocBody),
    ("alloca", proc ["sz"] ["$a", "$v"] allocaBody),
    ("galloc", proc ["sz"] ["i", "$a", "$v"] gallocBody),
    ("calloc", proc ["n", "m"] ["sz", "i", "$a", "$v"] callocBody),
    ("free", proc ["p", "p$b", "p$e"] ["$a", "$v"] freeBody),
    ("realloc", proc ["p", "p$b", "p$e", "sz"] ["i", "k", "$a", "$v"] reallocBody),
    ("memcpy", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memcpyBody),
    ("memmove", proc ["d", "d$b", "d$e", "s", "s$b", "s$e", "n"] ["i", "$a", "$v"] memmoveBody),
    ("memset", proc ["d", "d$b", "d$e", "c", "n"] ["i", "$a", "$v"] memsetBody),
    ("memcmp", proc ["a", "a$b", "a$e", "b", "b$b", "b$e", "n"] ["i", "r", "$a", "$v"] memcmpBody),
    ("strlen", proc ["s", "s$b", "s$e"] ["i", "c", "$a", "$v"] strlenBody),
    ("memchr", proc ["s", "s$b", "s$e", "c", "n"] ["i", "x", "go", "$a", "$v"] memchrBody),
    ("main", proc [] ["a", "b", "c", "nsym", "pos", "w", "i", "k", "v", "x", "y", "$a", "$v"] mainBody),
    ("bit_width", proc ["x"] ["r", "$a", "$v"] bit_widthBody),
    ("build_direct_lookup", proc ["t", "t$b", "t$e", "topw", "vals", "vals$b", "vals$e", "kind"] ["tsize", "goal", "a", "b", "i", "k", "tmp", "$a", "$v"] build_direct_lookupBody)]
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

end LHL.Bench.Memsafe.T168
