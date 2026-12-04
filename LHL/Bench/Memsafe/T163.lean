/-
  memsafe benchmark `memsafe_163`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T163Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T163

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
  G "h_m" ::= BV.udiv 64 (G "$n") 4 ;;
  CALL "malloc" [BV.add 64 (BV.mul 64 4 (G "h_m")) 1] ;;
  (G "h_out" ::= G "ret_malloc" + 0 ;;
   G "h_out$b" ::= G "ret_malloc$b" ;;
   G "h_out$e" ::= G "ret_malloc$e") ;;
  IF (G "h_out" ==? 0) (
    G "h_nomem" ::= 1) (
    G "h_pos" ::= 0 ;;
    G "h_valid" ::= 0 ;;
    G "h_i" ::= 0 ;;
    WHILE (G "h_i" <? G "h_m") (
      ("$a" ::= G "$in" + 4 * G "h_i" ;;
       ASSERT (G "$in$b" <=? G "$in" + 4 * G "h_i" &&? G "$in" + 4 * G "h_i" + 1 <=? G "$in$e") ;;
       G "h_b0" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= G "$in" + (4 * G "h_i" + 1) ;;
       ASSERT (G "$in$b" <=? G "$in" + (4 * G "h_i" + 1) &&? G "$in" + (4 * G "h_i" + 1) + 1 <=? G "$in$e") ;;
       G "h_b1" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= G "$in" + (4 * G "h_i" + 2) ;;
       ASSERT (G "$in$b" <=? G "$in" + (4 * G "h_i" + 2) &&? G "$in" + (4 * G "h_i" + 2) + 1 <=? G "$in$e") ;;
       G "h_b2" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= G "$in" + (4 * G "h_i" + 3) ;;
       ASSERT (G "$in$b" <=? G "$in" + (4 * G "h_i" + 3) &&? G "$in" + (4 * G "h_i" + 3) + 1 <=? G "$in$e") ;;
       G "h_b3" ::= A "mem" (V "$a") + 256 * 0) ;;
      G "h_v" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (G "h_b0") (BV.shl 32 (G "h_b1") 8)) (BV.shl 32 (G "h_b2") 16)) (BV.shl 32 (G "h_b3") 24) ;;
      WHEN (G "h_v" >=? 2147483648) (G "h_v" ::= G "h_v" - 4294967296) ;;
      CALL "scalar_ok" [G "h_v"] ;;
      G "h_valid" ::= BV.add 64 (G "h_valid") (G "ret_scalar_ok") ;;
      CALL "put_scalar" [G "h_v", G "h_out" + G "h_pos", G "h_out$b", G "h_out$e"] ;;
      G "h_pos" ::= G "h_pos" + G "ret_put_scalar" ;;
      G "h_i" ::= BV.add 64 (G "h_i") 1) ;;
    "$v" ::= 0 ;;
    "$a" ::= G "h_out" + G "h_pos" ;;
    ASSERT (G "h_out$b" <=? G "h_out" + G "h_pos" &&? G "h_out" + G "h_pos" + 1 <=? G "h_out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP)

def next_scalarBody : Cmd :=
  ("$v" ::= -1 ;;
   "$a" ::= V "out" + 0 ;;
   ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  WHEN (V "len" ==? 0) (
    G "ret_next_scalar" ::= 0 ;;
    RET) ;;
  IF (V "len" <? 0) (
    "end" ::= V "s" + 4 ;;
    "end$b" ::= V "s$b" ;;
    "end$e" ::= V "s$e") (
    "end" ::= V "s" + V "len" ;;
    "end$b" ::= V "s$b" ;;
    "end$e" ::= V "s$e") ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("s" ::= V "s" + 1 ;;
   "s$b" ::= V "s$b" ;;
   "s$e" ::= V "s$e") ;;
  WHEN (V "x" <? 128) (
    ("$v" ::= V "x" ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_next_scalar" ::= 1 ;;
    RET) ;;
  WHEN (BV.sub 32 (V "x") 194 >? 50) (
    G "ret_next_scalar" ::= -3 ;;
    RET) ;;
  WHEN (V "x" <? 224) (
    WHEN (V "end" <=? V "s") (
      G "ret_next_scalar" ::= -3 ;;
      RET) ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 32 (V "c") 192 !=? 128) (
      G "ret_next_scalar" ::= -3 ;;
      RET) ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 31) 6) (BV.band 32 (V "c") 63) ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_next_scalar" ::= 2 ;;
    RET) ;;
  WHEN (V "x" <? 240) (
    WHEN (V "end" <=? V "s" + 1) (
      G "ret_next_scalar" ::= -3 ;;
      RET) ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 32 (V "c") 192 !=? 128) (
      G "ret_next_scalar" ::= -3 ;;
      RET) ;;
    ("$a" ::= V "s" + 1 ;;
     ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 32 (V "c") 192 !=? 128) (
      G "ret_next_scalar" ::= -3 ;;
      RET) ;;
    WHEN (V "x" ==? 237) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >? 159) (
        G "ret_next_scalar" ::= -3 ;;
        RET)) ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "s" + 1 ;;
     ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
     "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
    "x" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 15) 12) (BV.shl 32 (BV.band 32 (V "c") 63) 6)) (BV.band 32 (V "c1") 63) ;;
    WHEN (V "x" <? 2048) (
      G "ret_next_scalar" ::= -3 ;;
      RET) ;;
    ("$v" ::= V "x" ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_next_scalar" ::= 3 ;;
    RET) ;;
  WHEN (V "end" <=? V "s" + 2) (
    G "ret_next_scalar" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 32 (V "c") 192 !=? 128) (
    G "ret_next_scalar" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "s" + 1 ;;
   ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 32 (V "c") 192 !=? 128) (
    G "ret_next_scalar" ::= -3 ;;
    RET) ;;
  ("$a" ::= V "s" + 2 ;;
   ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 32 (V "c") 192 !=? 128) (
    G "ret_next_scalar" ::= -3 ;;
    RET) ;;
  IF (V "x" ==? 240) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" <? 144) (
      G "ret_next_scalar" ::= -3 ;;
      RET)) (
    WHEN (V "x" ==? 244) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >? 143) (
        G "ret_next_scalar" ::= -3 ;;
        RET))) ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "s" + 1 ;;
   ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
   "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "s" + 2 ;;
   ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
   "c2" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "x") 7) 18) (BV.shl 32 (BV.band 32 (V "c") 63) 12)) (BV.shl 32 (BV.band 32 (V "c1") 63) 6)) (BV.band 32 (V "c2") 63) ;;
   "$a" ::= V "out" + 0 ;;
   ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_next_scalar" ::= 4 ;;
  RET

def scalar_okBody : Cmd :=
  WHEN (BV.sub 32 (V "v") 55296 >? 2047 &&? BV.cast 32 (V "v") <? 1114112) (
    G "ret_scalar_ok" ::= 1 ;;
    RET) ;;
  G "ret_scalar_ok" ::= 0 ;;
  RET

def put_scalarBody : Cmd :=
  IF (V "v" <? 0) (
    G "ret_put_scalar" ::= 0 ;;
    RET) (
    IF (V "v" <? 128) (
      ("$v" ::= V "v" ;;
       "$a" ::= V "out" + 0 ;;
       ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_put_scalar" ::= 1 ;;
      RET) (
      IF (V "v" <? 2048) (
        ("$v" ::= 192 + BV.lshr 32 (V "v") 6 ;;
         "$a" ::= V "out" + 0 ;;
         ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
         "$a" ::= V "out" + 1 ;;
         ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        G "ret_put_scalar" ::= 2 ;;
        RET) (
        IF (V "v" <? 65536) (
          ("$v" ::= 224 + BV.lshr 32 (V "v") 12 ;;
           "$a" ::= V "out" + 0 ;;
           ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 6) 63 ;;
           "$a" ::= V "out" + 1 ;;
           ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
           "$a" ::= V "out" + 2 ;;
           ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          G "ret_put_scalar" ::= 3 ;;
          RET) (
          IF (V "v" <? 1114112) (
            ("$v" ::= 240 + BV.lshr 32 (V "v") 18 ;;
             "$a" ::= V "out" + 0 ;;
             ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 12) 63 ;;
             "$a" ::= V "out" + 1 ;;
             ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 128 + BV.band 32 (BV.lshr 32 (V "v") 6) 63 ;;
             "$a" ::= V "out" + 2 ;;
             ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= 128 + BV.band 32 (V "v") 63 ;;
             "$a" ::= V "out" + 3 ;;
             ASSERT (V "out$b" <=? V "out" + 3 &&? V "out" + 3 + 1 <=? V "out$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            G "ret_put_scalar" ::= 4 ;;
            RET) (
            G "ret_put_scalar" ::= 0 ;;
            RET)))))

/-- The input as `m = n / 4` little-endian 32-bit signed values, each built from
its four bytes, tested with `scalar_ok` of the library code and written with
`put_scalar` of the library code at the output cursor, into an output
buffer of `4 * m + 1` bytes (checked for NULL, as its size grows with the
input), which then gets a zero byte after the last written byte. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_next_scalar" : GVar), ("ret_scalar_ok" : GVar), ("ret_put_scalar" : GVar), ("h_nomem" : GVar), ("h_m" : GVar), ("h_pos" : GVar), ("h_valid" : GVar), ("h_i" : GVar), ("h_v" : GVar), ("h_b0" : GVar), ("h_b1" : GVar), ("h_b2" : GVar), ("h_b3" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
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
    ("main", proc [] ["$a", "$v"] mainBody),
    ("next_scalar", proc ["s", "s$b", "s$e", "len", "out", "out$b", "out$e"] ["end", "end$b", "end$e", "c", "c1", "c2", "x", "$a", "$v"] next_scalarBody),
    ("scalar_ok", proc ["v"] ["$a", "$v"] scalar_okBody),
    ("put_scalar", proc ["v", "out", "out$b", "out$e"] ["$a", "$v"] put_scalarBody)]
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

end LHL.Bench.Memsafe.T163
