/-
  memsafe benchmark `memsafe_089`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T089Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T089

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
  CALL "malloc" [4] ;;
  (G "h_res" ::= G "ret_malloc" + 0 ;;
   G "h_res$b" ::= G "ret_malloc$b" ;;
   G "h_res$e" ::= G "ret_malloc$e") ;;
  CALL "malloc" [8] ;;
  (G "h_sh_out" ::= G "ret_malloc" + 0 ;;
   G "h_sh_out$b" ::= G "ret_malloc$b" ;;
   G "h_sh_out$e" ::= G "ret_malloc$e") ;;
  CALL "malloc" [4] ;;
  (G "h_fin" ::= G "ret_malloc" + 0 ;;
   G "h_fin$b" ::= G "ret_malloc$b" ;;
   G "h_fin$e" ::= G "ret_malloc$e") ;;
  G "h_carry" ::= 0 ;;
  G "h_sh" ::= 0 ;;
  G "h_pos" ::= 1 ;;
  G "h_prefix" ::= 4 ;;
  G "h_chunk" ::= 1 ;;
  G "h_count" ::= 0 ;;
  G "h_acc" ::= 0 ;;
  G "h_rv" ::= 0 ;;
  WHEN (G "$n" >? 0) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_prefix" ::= 4 + BV.band 32 (V "b") 3 ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_chunk" ::= 1 + BV.band 32 (BV.lshr 32 (V "b") 2) 3) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? G "h_pos" <? G "$n") (
    "end" ::= G "h_pos" + G "h_chunk" ;;
    WHEN (G "$n" <? V "end") ("end" ::= G "$n") ;;
    CALL "read_prefixed" [(G "h_res" + 0 : Expr), (G "h_res$b" : Expr), (G "h_res$e" : Expr), (G "h_sh_out" + 0 : Expr), (G "h_sh_out$b" : Expr), (G "h_sh_out$e" : Expr), (G "h_fin" + 0 : Expr), (G "h_fin$b" : Expr), (G "h_fin$e" : Expr), (G "h_carry" : Expr), (G "h_sh" : Expr), (G "$in" + G "h_pos" : Expr), (G "$in$b" : Expr), (G "$in$e" : Expr), (G "$in" + V "end" : Expr), (G "$in$b" : Expr), (G "$in$e" : Expr), (G "h_prefix" : Expr)] ;;
    G "h_rv" ::= G "ret_read_prefixed" ;;
    IF (G "h_rv" <? 0) (
      "go" ::= 0) (
      G "h_pos" ::= G "h_pos" + G "h_rv" ;;
      ("$a" ::= G "h_fin" + 0 ;;
       ASSERT (G "h_fin$b" <=? G "h_fin" + 0 &&? G "h_fin" + 0 + 4 <=? G "h_fin$e") ;;
       "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      IF (V "f" !=? 0) (
        G "h_count" ::= G "h_count" + 1 ;;
        ("$a" ::= G "h_res" + 0 ;;
         ASSERT (G "h_res$b" <=? G "h_res" + 0 &&? G "h_res" + 0 + 4 <=? G "h_res$e") ;;
         "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        G "h_acc" ::= BV.add 64 (BV.mul 64 (G "h_acc") 31) (V "r") ;;
        G "h_carry" ::= 0 ;;
        G "h_sh" ::= 0) (
        ("$a" ::= G "h_res" + 0 ;;
         ASSERT (G "h_res$b" <=? G "h_res" + 0 &&? G "h_res" + 0 + 4 <=? G "h_res$e") ;;
         G "h_carry" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "$a" ::= G "h_sh_out" + 0 ;;
        ASSERT (G "h_sh_out$b" <=? G "h_sh_out" + 0 &&? G "h_sh_out" + 0 + 8 <=? G "h_sh_out$e") ;;
        G "h_sh" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0))))))))))

def read_prefixedBody : Cmd :=
  "k" ::= BV.cast 8 (BV.sub 32 (BV.shl 32 1 (V "prefix")) 1) ;;
  "n" ::= V "carry" ;;
  ("start" ::= V "in" + 0 ;;
   "start$b" ::= V "in$b" ;;
   "start$e" ::= V "in$e") ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "sh_out" + 0 ;;
   ASSERT (V "sh_out$b" <=? V "sh_out" + 0 &&? V "sh_out" + 0 + 8 <=? V "sh_out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "fin" + 0 ;;
   ASSERT (V "fin$b" <=? V "fin" + 0 &&? V "fin" + 0 + 4 <=? V "fin$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  WHEN (V "n" ==? 0) (
    ("$a" ::= V "in" + 0 ;;
     ASSERT (V "in$b" <=? V "in" + 0 &&? V "in" + 0 + 1 <=? V "in$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 32 (V "c") (V "k") !=? V "k") (
      ("$a" ::= V "in" + 0 ;;
       ASSERT (V "in$b" <=? V "in" + 0 &&? V "in" + 0 + 1 <=? V "in$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$v" ::= BV.band 32 (V "c") (V "k") ;;
       "$a" ::= V "res" + 0 ;;
       ASSERT (V "res$b" <=? V "res" + 0 &&? V "res" + 0 + 4 <=? V "res$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      ("$v" ::= 1 ;;
       "$a" ::= V "fin" + 0 ;;
       ASSERT (V "fin$b" <=? V "fin" + 0 &&? V "fin" + 0 + 4 <=? V "fin$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      G "ret_read_prefixed" ::= 1 ;;
      RET) ;;
    "n" ::= V "k" ;;
    ("in" ::= V "in" + 1 ;;
     "in$b" ::= V "in$b" ;;
     "in$e" ::= V "in$e") ;;
    WHEN (V "in" ==? V "last") (
      ("$v" ::= V "n" ;;
       "$a" ::= V "res" + 0 ;;
       ASSERT (V "res$b" <=? V "res" + 0 &&? V "res" + 0 + 4 <=? V "res$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      G "ret_read_prefixed" ::= V "in" - V "start" ;;
      RET)) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "in" !=? V "last") (
    ("$a" ::= V "in" + 0 ;;
     ASSERT (V "in$b" <=? V "in" + 0 &&? V "in" + 0 + 1 <=? V "in$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "add" ::= BV.band 32 (V "c") 127 ;;
    WHEN (V "sh" >=? 32) (
      G "ret_read_prefixed" ::= -1 ;;
      RET) ;;
    WHEN (BV.lshr 32 4294967295 (V "sh") <? V "add") (
      G "ret_read_prefixed" ::= -1 ;;
      RET) ;;
    "add" ::= BV.shl 32 (V "add") (V "sh") ;;
    WHEN (BV.sub 32 4294967295 (V "add") <? V "n") (
      G "ret_read_prefixed" ::= -1 ;;
      RET) ;;
    "n" ::= BV.add 32 (V "n") (V "add") ;;
    ("$a" ::= V "in" + 0 ;;
     ASSERT (V "in$b" <=? V "in" + 0 &&? V "in" + 0 + 1 <=? V "in$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (BV.band 32 (V "c") 128 ==? 0) (
      "go" ::= 0) (
      ("in" ::= V "in" + 1 ;;
       "in$b" ::= V "in$b" ;;
       "in$e" ::= V "in$e") ;;
      "sh" ::= BV.add 64 (V "sh") 7)) ;;
  ("$v" ::= V "sh" ;;
   "$a" ::= V "sh_out" + 0 ;;
   ASSERT (V "sh_out$b" <=? V "sh_out" + 0 &&? V "sh_out" + 0 + 8 <=? V "sh_out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  WHEN (V "in" ==? V "last") (
    ("$v" ::= V "n" ;;
     "$a" ::= V "res" + 0 ;;
     ASSERT (V "res$b" <=? V "res" + 0 &&? V "res" + 0 + 4 <=? V "res$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    G "ret_read_prefixed" ::= V "in" - V "start" ;;
    RET) ;;
  ("$v" ::= V "n" ;;
   "$a" ::= V "res" + 0 ;;
   ASSERT (V "res$b" <=? V "res" + 0 &&? V "res" + 0 + 4 <=? V "res$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "fin" + 0 ;;
   ASSERT (V "fin$b" <=? V "fin" + 0 &&? V "fin" + 0 + 4 <=? V "fin$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_read_prefixed" ::= V "in" + 1 - V "start" ;;
  RET

/-- A decoder of prefixed integers: the first byte keeps its low `prefix` bits;
when they are all ones, base-128 groups follow, low group first, the top bit
of each byte set when another follows; the value must fit 32 bits. The
decoder may receive an integer in pieces: `carry` and `sh` resume a
partial one, and `*fin` tells whether it is complete. The harness decodes
integers one after another from the second input byte, with a prefix of
4 + (byte 0 & 3) bits, handing over at most 1 + ((byte 0 >> 2) & 3) bytes
per call; `h_acc := h_acc * 31 + value` (mod 2^64) over the complete ones. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_read_prefixed" : GVar), ("h_res" : GVar), ("h_res$b" : GVar), ("h_res$e" : GVar), ("h_sh_out" : GVar), ("h_sh_out$b" : GVar), ("h_sh_out$e" : GVar), ("h_fin" : GVar), ("h_fin$b" : GVar), ("h_fin$e" : GVar), ("h_carry" : GVar), ("h_sh" : GVar), ("h_pos" : GVar), ("h_prefix" : GVar), ("h_chunk" : GVar), ("h_count" : GVar), ("h_acc" : GVar), ("h_rv" : GVar)]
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
    ("main", proc [] ["b", "f", "r", "end", "go", "$a", "$v"] mainBody),
    ("read_prefixed", proc [("res" : Var), ("res$b" : Var), ("res$e" : Var), ("sh_out" : Var), ("sh_out$b" : Var), ("sh_out$e" : Var), ("fin" : Var), ("fin$b" : Var), ("fin$e" : Var), ("carry" : Var), ("sh" : Var), ("in" : Var), ("in$b" : Var), ("in$e" : Var), ("last" : Var), ("last$b" : Var), ("last$e" : Var), ("prefix" : Var)] ["start", "start$b", "start$e", "k", "n", "add", "c", "go", "$a", "$v"] read_prefixedBody)]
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

end LHL.Bench.Memsafe.T089
