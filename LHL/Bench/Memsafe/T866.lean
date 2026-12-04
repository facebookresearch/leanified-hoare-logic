/-
  memsafe benchmark `memsafe_866`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T866Wf.lean`.

  SPDX-License-Identifier: Apache-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T866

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
   (CALL "malloc" [16] ;;
    G "h_c" ::= G "ret_malloc" + 0 ;;
    G "h_c$b" ::= G "ret_malloc$b" ;;
    G "h_c$e" ::= G "ret_malloc$e") ;;
   (("$v" ::= G "$in" ;;
     "$a" ::= G "h_c" + 0 ;;
     ASSERT (G "h_c$b" <=? G "h_c" + 0 &&? G "h_c" + 0 + 8 <=? G "h_c$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "$in$b" ;;
     "mend"⟦V "$a"⟧ ::= G "$in$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= G "$n" ;;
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
   (CALL "malloc" [16] ;;
    G "h_o" ::= G "ret_malloc" + 0 ;;
    G "h_o$b" ::= G "ret_malloc$b" ;;
    G "h_o$e" ::= G "ret_malloc$e") ;;
   (CALL "alloca" [8] ;;
    G "h_stp" ::= G "ret_alloca" + 0 ;;
    G "h_stp$b" ::= G "ret_alloca$b" ;;
    G "h_stp$e" ::= G "ret_alloca$e") ;;
   CALL "to_strict" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_o" + 0, G "h_o$b", G "h_o$e", G "h_stp" + 0, G "h_stp$b", G "h_stp$e"] ;;
   G "h_r" ::= G "ret_to_strict") ;;
  G "stk_top" ::= V "$sp"

def to_strictBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [48] ;;
    "bd" ::= G "ret_alloca" + 0 ;;
    "bd$b" ::= G "ret_alloca$b" ;;
    "bd$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   CALL "seek_loose" [V "s" + 0, V "s$b", V "s$e", V "np" + 0, V "np$b", V "np$e", 0] ;;
   WHEN (G "ret_seek_loose" ==? 0) (
     G "ret_to_strict" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 4 <=? V "np$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "x" ==? 0) (
     CALL "take_any_item" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", 0, 0, 0, 0, 0, 0] ;;
     WHEN (G "ret_take_any_item" ==? 0) (
       G "ret_to_strict" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("z" ::= 0 ;;
      "z$b" ::= 0 ;;
      "z$e" ::= 0) ;;
     ("$v" ::= V "z" ;;
      "$a" ::= V "ost" + 0 ;;
      ASSERT (V "ost$b" <=? V "ost" + 0 &&? V "ost" + 0 + 8 <=? V "ost$e") ;;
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
     G "ret_to_strict" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "alloca" [8] ;;
    "lp" ::= G "ret_alloca" + 0 ;;
    "lp$b" ::= G "ret_alloca$b" ;;
    "lp$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "s" + 8 ;;
    ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   "x" ::= 0 ;;
   CALL "open_grow" [V "bd" + 0, V "bd$b", V "bd$e", V "l"] ;;
   WHEN (G "ret_open_grow" !=? 0) (
     CALL "convert" [V "s" + 0, V "s$b", V "s$e", V "bd" + 0, V "bd$b", V "bd$e", 0, 0, 0] ;;
     WHEN (G "ret_convert" !=? 0) (
       CALL "finish_b" [V "bd" + 0, V "bd$b", V "bd$e", V "ost" + 0, V "ost$b", V "ost$e", V "lp" + 0, V "lp$b", V "lp$e"] ;;
       WHEN (G "ret_finish_b" !=? 0) ("x" ::= 1))) ;;
   WHEN (V "x" ==? 0) (
     CALL "drop_b" [V "bd" + 0, V "bd$b", V "bd$e"] ;;
     G "ret_to_strict" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "ost" + 0 ;;
    ASSERT (V "ost$b" <=? V "ost" + 0 &&? V "ost" + 0 + 8 <=? V "ost$e") ;;
    "q" ::= A "mem" (V "$a") ;;
    "q$b" ::= A "mbase" (V "$a") ;;
    "q$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "lp" + 0 ;;
    ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   (("$v" ::= V "q" ;;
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
    "$v" ::= V "l" ;;
    "$a" ::= V "out" + 8 ;;
    ASSERT (V "out$b" <=? V "out" + 8 &&? V "out" + 8 + 8 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_to_strict" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def seek_looseBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (WHEN (V "depth" >? 128) (
     G "ret_seek_loose" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "alloca" [16] ;;
    "cp" ::= G "ret_alloca" + 0 ;;
    "cp$b" ::= G "ret_alloca$b" ;;
    "cp$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "cp" + 0, V "cp$b", V "cp$e", V "s" + 0, V "s$b", V "s$e", 16] ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "found" + 0 ;;
    ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   (CALL "alloca" [16] ;;
    "ct" ::= G "ret_alloca" + 0 ;;
    "ct$b" ::= G "ret_alloca$b" ;;
    "ct$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "tp" ::= G "ret_alloca" + 0 ;;
    "tp$b" ::= G "ret_alloca$b" ;;
    "tp$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [8] ;;
    "hp" ::= G "ret_alloca" + 0 ;;
    "hp$b" ::= G "ret_alloca$b" ;;
    "hp$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "ip" ::= G "ret_alloca" + 0 ;;
    "ip$b" ::= G "ret_alloca$b" ;;
    "ip$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "cp" + 8 ;;
    ASSERT (V "cp$b" <=? V "cp" + 8 &&? V "cp" + 8 + 8 <=? V "cp$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHILE (V "l" >? 0) (
     CALL "take_any_loose" [(V "cp" + 0 : Expr), (V "cp$b" : Expr), (V "cp$e" : Expr), (V "ct" + 0 : Expr), (V "ct$b" : Expr), (V "ct$e" : Expr), (V "tp" + 0 : Expr), (V "tp$b" : Expr), (V "tp$e" : Expr), (V "hp" + 0 : Expr), (V "hp$b" : Expr), (V "hp$e" : Expr), (V "found" + 0 : Expr), (V "found$b" : Expr), (V "found$e" : Expr), (V "ip" + 0 : Expr), (V "ip$b" : Expr), (V "ip$e" : Expr)] ;;
     WHEN (G "ret_take_any_loose" ==? 0) (
       G "ret_seek_loose" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "found" + 0 ;;
      ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
      "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "f" !=? 0) (
       G "ret_seek_loose" ::= 1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "tp" + 0 ;;
      ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (BV.band 32 (V "t") 536870912 !=? 0) (
       ("$a" ::= V "tp" + 0 ;;
        ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       CALL "is_str" [V "t"] ;;
       WHEN (G "ret_is_str" !=? 0) (
         ("$v" ::= 1 ;;
          "$a" ::= V "found" + 0 ;;
          ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
         G "ret_seek_loose" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "hp" + 0 ;;
        ASSERT (V "hp$b" <=? V "hp" + 0 &&? V "hp" + 0 + 8 <=? V "hp$e") ;;
        "hl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       CALL "skip_n" [V "ct" + 0, V "ct$b", V "ct$e", V "hl"] ;;
       WHEN (G "ret_skip_n" ==? 0) (
         G "ret_seek_loose" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       CALL "seek_loose" [V "ct" + 0, V "ct$b", V "ct$e", V "found" + 0, V "found$b", V "found$e", V "depth" + 1] ;;
       WHEN (G "ret_seek_loose" ==? 0) (
         G "ret_seek_loose" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "found" + 0 ;;
        ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
        "f" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "f" !=? 0) (
         G "ret_seek_loose" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     "$a" ::= V "cp" + 8 ;;
     ASSERT (V "cp$b" <=? V "cp" + 8 &&? V "cp" + 8 + 8 <=? V "cp$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   G "ret_seek_loose" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def take_any_itemBody : Cmd :=
  CALL "take_item" [(V "s" + 0 : Expr), (V "s$b" : Expr), (V "s$e" : Expr), (V "out" + 0 : Expr), (V "out$b" : Expr), (V "out$e" : Expr), (V "otag" + 0 : Expr), (V "otag$b" : Expr), (V "otag$e" : Expr), (V "ohl" + 0 : Expr), (V "ohl$b" : Expr), (V "ohl$e" : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (0 : Expr)] ;;
  G "ret_take_any_item" ::= G "ret_take_item" ;;
  RET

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

def convertBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (ASSERT (BV.band 32 (V "st") 536870912 ==? 0) ;;
   WHEN (V "depth" >? 128) (
     G "ret_convert" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "alloca" [16] ;;
    "ct" ::= G "ret_alloca" + 0 ;;
    "ct$b" ::= G "ret_alloca$b" ;;
    "ct$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "tp" ::= G "ret_alloca" + 0 ;;
    "tp$b" ::= G "ret_alloca$b" ;;
    "tp$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [8] ;;
    "hp" ::= G "ret_alloca" + 0 ;;
    "hp$b" ::= G "ret_alloca$b" ;;
    "hp$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "ip" ::= G "ret_alloca" + 0 ;;
    "ip$b" ::= G "ret_alloca$b" ;;
    "ip$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [48] ;;
    "sto" ::= G "ret_alloca" + 0 ;;
    "sto$b" ::= G "ret_alloca$b" ;;
    "sto$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "s" + 8 ;;
    ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHILE (V "l" >? 0) (
     WHEN (V "eoc" !=? 0) (
       CALL "take_end" [V "s" + 0, V "s$b", V "s$e"] ;;
       WHEN (G "ret_take_end" !=? 0) (
         G "ret_convert" ::= 1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     "cst" ::= V "st" ;;
     CALL "take_any_loose" [(V "s" + 0 : Expr), (V "s$b" : Expr), (V "s$e" : Expr), (V "ct" + 0 : Expr), (V "ct$b" : Expr), (V "ct$e" : Expr), (V "tp" + 0 : Expr), (V "tp$b" : Expr), (V "tp$e" : Expr), (V "hp" + 0 : Expr), (V "hp$b" : Expr), (V "hp$e" : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (V "ip" + 0 : Expr), (V "ip$b" : Expr), (V "ip$e" : Expr)] ;;
     WHEN (G "ret_take_any_loose" ==? 0) (
       G "ret_convert" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     IF (V "st" !=? 0) (
       ("$a" ::= V "tp" + 0 ;;
        ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (BV.band 32 (V "t") (BV.compl 32 536870912) !=? V "st") (
         G "ret_convert" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       "oc" ::= V "b" + 0 ;;
       "oc$b" ::= V "b$b" ;;
       "oc$e" ::= V "b$e") (
       ("$a" ::= V "tp" + 0 ;;
        ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
        "ot" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       ("$a" ::= V "tp" + 0 ;;
        ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (BV.band 32 (V "t") 536870912 !=? 0) (
         ("$a" ::= V "tp" + 0 ;;
          ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
          "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         CALL "is_str" [V "t"] ;;
         WHEN (G "ret_is_str" !=? 0) (
           "ot" ::= BV.band 32 (V "ot") (BV.compl 32 536870912) ;;
           "cst" ::= V "ot")) ;;
       CALL "add_tagged" [V "b" + 0, V "b$b", V "b$e", V "sto" + 0, V "sto$b", V "sto$e", V "ot"] ;;
       WHEN (G "ret_add_tagged" ==? 0) (
         G "ret_convert" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       "oc" ::= V "sto" + 0 ;;
       "oc$b" ::= V "sto$b" ;;
       "oc$e" ::= V "sto$e") ;;
     ("$a" ::= V "ip" + 0 ;;
      ASSERT (V "ip$b" <=? V "ip" + 0 &&? V "ip" + 0 + 4 <=? V "ip$e") ;;
      "ind" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     IF (V "ind" !=? 0) (
       CALL "convert" [V "s" + 0, V "s$b", V "s$e", V "oc" + 0, V "oc$b", V "oc$e", V "cst", 1, V "depth" + 1] ;;
       WHEN (G "ret_convert" ==? 0) (
         G "ret_convert" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
       WHEN (G "ret_flush_b" ==? 0) (
         G "ret_convert" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) (
       ("$a" ::= V "hp" + 0 ;;
        ASSERT (V "hp$b" <=? V "hp" + 0 &&? V "hp" + 0 + 8 <=? V "hp$e") ;;
        "hl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       CALL "skip_n" [V "ct" + 0, V "ct$b", V "ct$e", V "hl"] ;;
       WHEN (G "ret_skip_n" ==? 0) (
         G "ret_convert" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "tp" + 0 ;;
        ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       IF (BV.band 32 (V "t") 536870912 !=? 0) (
         CALL "convert" [V "ct" + 0, V "ct$b", V "ct$e", V "oc" + 0, V "oc$b", V "oc$e", V "cst", 0, V "depth" + 1] ;;
         WHEN (G "ret_convert" ==? 0) (
           G "ret_convert" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) (
         ("$a" ::= V "ct" + 0 ;;
          ASSERT (V "ct$b" <=? V "ct" + 0 &&? V "ct" + 0 + 8 <=? V "ct$e") ;;
          "d" ::= A "mem" (V "$a") ;;
          "d$b" ::= A "mbase" (V "$a") ;;
          "d$e" ::= A "mend" (V "$a")) ;;
         ("$a" ::= V "ct" + 8 ;;
          ASSERT (V "ct$b" <=? V "ct" + 8 &&? V "ct" + 8 + 8 <=? V "ct$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
         CALL "add_bytes" [V "oc" + 0, V "oc$b", V "oc$e", V "d" + 0, V "d$b", V "d$e", V "x"] ;;
         WHEN (G "ret_add_bytes" ==? 0) (
           G "ret_convert" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) ;;
       CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
       WHEN (G "ret_flush_b" ==? 0) (
         G "ret_convert" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     "$a" ::= V "s" + 8 ;;
     ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   IF (V "eoc" ==? 0) (
     G "ret_convert" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     G "ret_convert" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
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

def take_any_looseBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (IF (V "found" !=? 0) (
     "fp" ::= V "found" + 0 ;;
     "fp$b" ::= V "found$b" ;;
     "fp$e" ::= V "found$e") (
     CALL "alloca" [4] ;;
     "fp" ::= G "ret_alloca" + 0 ;;
     "fp$b" ::= G "ret_alloca$b" ;;
     "fp$e" ::= G "ret_alloca$e") ;;
   CALL "take_item" [(V "s" + 0 : Expr), (V "s$b" : Expr), (V "s$e" : Expr), (V "out" + 0 : Expr), (V "out$b" : Expr), (V "out$e" : Expr), (V "otag" + 0 : Expr), (V "otag$b" : Expr), (V "otag$e" : Expr), (V "ohl" + 0 : Expr), (V "ohl$b" : Expr), (V "ohl$e" : Expr), (V "fp" + 0 : Expr), (V "fp$b" : Expr), (V "fp$e" : Expr), (V "open" + 0 : Expr), (V "open$b" : Expr), (V "open$e" : Expr), (1 : Expr)] ;;
   G "ret_take_any_loose" ::= G "ret_take_item" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def is_strBody : Cmd :=
  "u" ::= BV.band 32 (V "t") (BV.compl 32 536870912) ;;
  IF (V "u" ==? 4 ||? V "u" ==? 12 ||? V "u" ==? 18 ||? V "u" ==? 19 ||? V "u" ==? 20 ||? V "u" ==? 21 ||? V "u" ==? 22 ||? V "u" ==? 25 ||? V "u" ==? 26 ||? V "u" ==? 27 ||? V "u" ==? 28 ||? V "u" ==? 30) (
    G "ret_is_str" ::= 1 ;;
    RET) (
    G "ret_is_str" ::= 0 ;;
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

def take_itemBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "hd" ::= G "ret_alloca" + 0 ;;
    "hd$b" ::= G "ret_alloca$b" ;;
    "hd$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "hd" + 0, V "hd$b", V "hd$e", V "s" + 0, V "s$b", V "s$e", 16] ;;
   WHEN (V "out" ==? 0) (
     CALL "alloca" [16] ;;
     "out" ::= G "ret_alloca" + 0 ;;
     "out$b" ::= G "ret_alloca$b" ;;
     "out$e" ::= G "ret_alloca$e") ;;
   IF (V "ber" !=? 0) (
     ("$v" ::= 0 ;;
      "$a" ::= V "found" + 0 ;;
      ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     "$v" ::= 0 ;;
     "$a" ::= V "open" + 0 ;;
     ASSERT (V "open$b" <=? V "open" + 0 &&? V "open" + 0 + 4 <=? V "open$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) (
     ASSERT (V "found" ==? 0) ;;
     ASSERT (V "open" ==? 0)) ;;
   (CALL "alloca" [4] ;;
    "tp" ::= G "ret_alloca" + 0 ;;
    "tp$b" ::= G "ret_alloca$b" ;;
    "tp$e" ::= G "ret_alloca$e") ;;
   CALL "take_tag" [V "hd" + 0, V "hd$b", V "hd$e", V "tp" + 0, V "tp$b", V "tp$e"] ;;
   WHEN (G "ret_take_tag" ==? 0) (
     G "ret_take_item" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "otag" !=? 0) (
     ("$a" ::= V "tp" + 0 ;;
      ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "otag" + 0 ;;
     ASSERT (V "otag$b" <=? V "otag" + 0 &&? V "otag" + 0 + 4 <=? V "otag$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   (CALL "alloca" [1] ;;
    "lbp" ::= G "ret_alloca" + 0 ;;
    "lbp$b" ::= G "ret_alloca$b" ;;
    "lbp$e" ::= G "ret_alloca$e") ;;
   CALL "take_u8" [V "hd" + 0, V "hd$b", V "hd$e", V "lbp" + 0, V "lbp$b", V "lbp$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_take_item" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "s" + 8 ;;
    ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "hd" + 8 ;;
    ASSERT (V "hd$b" <=? V "hd" + 8 &&? V "hd" + 8 + 8 <=? V "hd$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   "hl" ::= BV.sub 64 (V "a") (V "b") ;;
   ("$a" ::= V "lbp" + 0 ;;
    ASSERT (V "lbp$b" <=? V "lbp" + 0 &&? V "lbp" + 0 + 1 <=? V "lbp$e") ;;
    "lb" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (BV.band 8 (V "lb") 128 ==? 0) (
     ("$a" ::= V "lbp" + 0 ;;
      ASSERT (V "lbp$b" <=? V "lbp" + 0 &&? V "lbp" + 0 + 1 <=? V "lbp$e") ;;
      "lb" ::= A "mem" (V "$a") + 256 * 0) ;;
     "len" ::= BV.add 64 (V "lb") (V "hl") ;;
     WHEN (V "ohl" !=? 0) (
       "$v" ::= V "hl" ;;
       "$a" ::= V "ohl" + 0 ;;
       ASSERT (V "ohl$b" <=? V "ohl" + 0 &&? V "ohl" + 0 + 8 <=? V "ohl$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP)) (
     ("$a" ::= V "lbp" + 0 ;;
      ASSERT (V "lbp$b" <=? V "lbp" + 0 &&? V "lbp" + 0 + 1 <=? V "lbp$e") ;;
      "lb" ::= A "mem" (V "$a") + 256 * 0) ;;
     "nb" ::= BV.band 8 (V "lb") 127 ;;
     (CALL "alloca" [8] ;;
      "lp" ::= G "ret_alloca" + 0 ;;
      "lp$b" ::= G "ret_alloca$b" ;;
      "lp$e" ::= G "ret_alloca$e") ;;
     "isopen" ::= 0 ;;
     WHEN (V "ber" !=? 0) (
       ("$a" ::= V "tp" + 0 ;;
        ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (BV.band 32 (V "t") 536870912 !=? 0 &&? V "nb" ==? 0) ("isopen" ::= 1)) ;;
     WHEN (V "isopen" ==? 1) (
       WHEN (V "ohl" !=? 0) (
         "$v" ::= V "hl" ;;
         "$a" ::= V "ohl" + 0 ;;
         ASSERT (V "ohl$b" <=? V "ohl" + 0 &&? V "ohl" + 0 + 8 <=? V "ohl$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
       ("$v" ::= 1 ;;
        "$a" ::= V "found" + 0 ;;
        ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       ("$v" ::= 1 ;;
        "$a" ::= V "open" + 0 ;;
        ASSERT (V "open$b" <=? V "open" + 0 &&? V "open" + 0 + 4 <=? V "open$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       CALL "take_sub" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", V "hl"] ;;
       G "ret_take_item" ::= G "ret_take_sub" ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     WHEN (V "nb" ==? 0 ||? V "nb" >? 4) (
       G "ret_take_item" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     CALL "take_be" [V "hd" + 0, V "hd$b", V "hd$e", V "lp" + 0, V "lp$b", V "lp$e", V "nb"] ;;
     WHEN (G "ret_take_be" ==? 0) (
       G "ret_take_item" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "lp" + 0 ;;
      ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
      "l64" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "l64" <? 128) (
       IF (V "ber" !=? 0) (
         "$v" ::= 1 ;;
         "$a" ::= V "found" + 0 ;;
         ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) (
         G "ret_take_item" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$a" ::= V "lp" + 0 ;;
      ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
      "l64" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (BV.lshr 64 (V "l64") (BV.mul 64 (BV.sub 64 (V "nb") 1) 8) ==? 0) (
       IF (V "ber" !=? 0) (
         "$v" ::= 1 ;;
         "$a" ::= V "found" + 0 ;;
         ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) (
         G "ret_take_item" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$a" ::= V "lp" + 0 ;;
      ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
      "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (BV.add 64 (BV.add 64 (V "len") (V "hl")) (V "nb") <? V "len") (
       G "ret_take_item" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "len" ::= BV.add 64 (V "len") (BV.add 64 (V "hl") (V "nb")) ;;
     WHEN (V "ohl" !=? 0) (
       "$v" ::= BV.add 64 (V "hl") (V "nb") ;;
       "$a" ::= V "ohl" + 0 ;;
       ASSERT (V "ohl$b" <=? V "ohl" + 0 &&? V "ohl" + 0 + 8 <=? V "ohl$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP)) ;;
   CALL "take_sub" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", V "len"] ;;
   G "ret_take_item" ::= G "ret_take_sub" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

def take_endBody : Cmd :=
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "l" >=? 2) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "d" ::= A "mem" (V "$a") ;;
     "d$b" ::= A "mbase" (V "$a") ;;
     "d$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "d" + 0 ;;
     ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "x" ==? 0) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
       "d" ::= A "mem" (V "$a") ;;
       "d$b" ::= A "mbase" (V "$a") ;;
       "d$e" ::= A "mend" (V "$a")) ;;
      ("$a" ::= V "d" + 1 ;;
       ASSERT (V "d$b" <=? V "d" + 1 &&? V "d" + 1 + 1 <=? V "d$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "x" ==? 0) (
        CALL "skip_n" [V "s" + 0, V "s$b", V "s$e", 2] ;;
        G "ret_take_end" ::= G "ret_skip_n" ;;
        RET))) ;;
  G "ret_take_end" ::= 0 ;;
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

def take_tagBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [1] ;;
    "bp" ::= G "ret_alloca" + 0 ;;
    "bp$b" ::= G "ret_alloca$b" ;;
    "bp$e" ::= G "ret_alloca$e") ;;
   CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "bp" + 0, V "bp$b", V "bp$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_take_tag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "bp" + 0 ;;
    ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "t" ::= BV.shl 32 (BV.band 32 (V "b") 224) 24 ;;
   ("$a" ::= V "bp" + 0 ;;
    ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "num" ::= BV.band 32 (V "b") 31 ;;
   WHEN (V "num" ==? 31) (
     (CALL "alloca" [8] ;;
      "vp" ::= G "ret_alloca" + 0 ;;
      "vp$b" ::= G "ret_alloca$b" ;;
      "vp$e" ::= G "ret_alloca$e") ;;
     CALL "take_b128" [V "s" + 0, V "s$b", V "s$e", V "vp" + 0, V "vp$b", V "vp$e"] ;;
     WHEN (G "ret_take_b128" ==? 0) (
       G "ret_take_tag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "vp" + 0 ;;
      ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "v" >? 536870911) (
       G "ret_take_tag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "vp" + 0 ;;
      ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "v" <? 31) (
       G "ret_take_tag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "vp" + 0 ;;
      ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "num" ::= BV.cast 32 (V "v")) ;;
   "t" ::= BV.bor 32 (V "t") (V "num") ;;
   WHEN (BV.band 32 (V "t") (BV.compl 32 536870912) ==? 0) (
     G "ret_take_tag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= V "t" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_take_tag" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

def take_subBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "take_n" [V "s" + 0, V "s$b", V "s$e", V "pp" + 0, V "pp$b", V "pp$e", V "n"] ;;
   WHEN (G "ret_take_n" ==? 0) (
     G "ret_take_sub" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
    "v" ::= A "mem" (V "$a") ;;
    "v$b" ::= A "mbase" (V "$a") ;;
    "v$e" ::= A "mend" (V "$a")) ;;
   (("$v" ::= V "v" ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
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
    "$v" ::= V "n" ;;
    "$a" ::= V "out" + 8 ;;
    ASSERT (V "out$b" <=? V "out" + 8 &&? V "out" + 8 + 8 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_take_sub" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def take_beBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("r" ::= 0 ;;
   (CALL "alloca" [8] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "take_n" [V "s" + 0, V "s$b", V "s$e", V "pp" + 0, V "pp$b", V "pp$e", V "k"] ;;
   WHEN (G "ret_take_n" ==? 0) (
     G "ret_take_be" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "k") (
     "r" ::= BV.shl 64 (V "r") 8 ;;
     ("$a" ::= V "pp" + 0 ;;
      ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "d" + V "i" ;;
      ASSERT (V "d$b" <=? V "d" + V "i" &&? V "d" + V "i" + 1 <=? V "d$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     "r" ::= BV.bor 64 (V "r") (V "c") ;;
     "i" ::= BV.add 64 (V "i") 1) ;;
   ("$v" ::= V "r" ;;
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
   G "ret_take_be" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

def take_b128Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("v" ::= 0 ;;
   (CALL "alloca" [1] ;;
    "bp" ::= G "ret_alloca" + 0 ;;
    "bp$b" ::= G "ret_alloca$b" ;;
    "bp$e" ::= G "ret_alloca$e") ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "bp" + 0, V "bp$b", V "bp$e"] ;;
     WHEN (G "ret_take_u8" ==? 0) (
       G "ret_take_b128" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     WHEN (BV.lshr 64 (V "v") 57 !=? 0) (
       G "ret_take_b128" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     WHEN (V "v" ==? 0) (
       ("$a" ::= V "bp" + 0 ;;
        ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
        "b" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "b" ==? 128) (
         G "ret_take_b128" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$a" ::= V "bp" + 0 ;;
      ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     "v" ::= BV.bor 64 (BV.shl 64 (V "v") 7) (BV.band 8 (V "b") 127) ;;
     ("$a" ::= V "bp" + 0 ;;
      ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (BV.band 8 (V "b") 128 ==? 0) ("go" ::= 0)) ;;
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
   G "ret_take_b128" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

/-- A view over the whole input holds tag-length-value elements in the loose
form. A first walk looks for open lengths or
constructed strings; when there are none, the first element is returned as
is. Otherwise every element is rewritten in the strict form into a growing
builder (the library code, initial capacity the input's length): open
lengths become definite, the pieces of a constructed string are concatenated
into one primitive string. Both walks recurse into constructed elements, to a
depth of 128.

Loop-body locals (views, cells, the child builder) are one stack object each
for the whole call, as the code reuses their storage; `continue` is the
`IF` around the rest of the body. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_to_strict" : GVar), ("ret_seek_loose" : GVar), ("ret_take_any_item" : GVar), ("ret_open_grow" : GVar), ("ret_convert" : GVar), ("ret_finish_b" : GVar), ("ret_drop_b" : GVar), ("ret_take_any_loose" : GVar), ("ret_is_str" : GVar), ("ret_skip_n" : GVar), ("ret_take_item" : GVar), ("ret_zero_b" : GVar), ("ret_start_b" : GVar), ("ret_take_end" : GVar), ("ret_add_tagged" : GVar), ("ret_flush_b" : GVar), ("ret_add_bytes" : GVar), ("ret_take_n" : GVar), ("ret_take_tag" : GVar), ("ret_take_u8" : GVar), ("ret_take_sub" : GVar), ("ret_take_be" : GVar), ("ret_add_u8" : GVar), ("ret_add_b128" : GVar), ("ret_add_sub" : GVar), ("ret_base_of" : GVar), ("ret_base_of$b" : GVar), ("ret_base_of$e" : GVar), ("ret_on_err" : GVar), ("ret_add_b" : GVar), ("ret_add_space" : GVar), ("ret_take_b128" : GVar), ("ret_add_u" : GVar), ("ret_reserve_b" : GVar), ("h_r" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_o" : GVar), ("h_o$b" : GVar), ("h_o$e" : GVar), ("h_stp" : GVar), ("h_stp$b" : GVar), ("h_stp$e" : GVar)]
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
    (("to_strict", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "ost", "ost$b", "ost$e"] [("bd" : Var), ("bd$b" : Var), ("bd$e" : Var), ("np" : Var), ("np$b" : Var), ("np$e" : Var), ("lp" : Var), ("lp$b" : Var), ("lp$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("x" : Var), ("l" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] to_strictBody) : PName × Proc),
    (("seek_loose", proc ["s", "s$b", "s$e", "found", "found$b", "found$e", "depth"] [("cp" : Var), ("cp$b" : Var), ("cp$e" : Var), ("ct" : Var), ("ct$b" : Var), ("ct$e" : Var), ("tp" : Var), ("tp$b" : Var), ("tp$e" : Var), ("hp" : Var), ("hp$b" : Var), ("hp$e" : Var), ("ip" : Var), ("ip$b" : Var), ("ip$e" : Var), ("l" : Var), ("t" : Var), ("f" : Var), ("hl" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] seek_looseBody) : PName × Proc),
    (("take_any_item", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "otag", "otag$b", "otag$e", "ohl", "ohl$b", "ohl$e"] ["$a", "$v"] take_any_itemBody) : PName × Proc),
    (("open_grow", proc ["b", "b$b", "b$e", "cap"] ["buf", "buf$b", "buf$e", "$a", "$v"] open_growBody) : PName × Proc),
    (("convert", proc ["s", "s$b", "s$e", "b", "b$b", "b$e", "st", "eoc", "depth"] [("ct" : Var), ("ct$b" : Var), ("ct$e" : Var), ("tp" : Var), ("tp$b" : Var), ("tp$e" : Var), ("hp" : Var), ("hp$b" : Var), ("hp$e" : Var), ("ip" : Var), ("ip$b" : Var), ("ip$e" : Var), ("oc" : Var), ("oc$b" : Var), ("oc$e" : Var), ("sto" : Var), ("sto$b" : Var), ("sto$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("l" : Var), ("t" : Var), ("cst" : Var), ("ot" : Var), ("ind" : Var), ("hl" : Var), ("go" : Var), ("x" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] convertBody) : PName × Proc),
    (("finish_b", proc ["b", "b$b", "b$e", "od", "od$b", "od$e", "ol", "ol$b", "ol$e"] ["buf", "buf$b", "buf$e", "z", "z$b", "z$e", "x", "l", "$a", "$v"] finish_bBody) : PName × Proc),
    (("drop_b", proc ["b", "b$b", "b$e"] ["buf", "buf$b", "buf$e", "z", "z$b", "z$e", "x", "$a", "$v"] drop_bBody) : PName × Proc),
    (("take_any_loose", proc [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("out" : Var), ("out$b" : Var), ("out$e" : Var), ("otag" : Var), ("otag$b" : Var), ("otag$e" : Var), ("ohl" : Var), ("ohl$b" : Var), ("ohl$e" : Var), ("found" : Var), ("found$b" : Var), ("found$e" : Var), ("open" : Var), ("open$b" : Var), ("open$e" : Var)] ["fp", "fp$b", "fp$e", "$a", "$v", "$sp"] take_any_looseBody) : PName × Proc),
    (("is_str", proc ["t"] ["u", "$a", "$v"] is_strBody) : PName × Proc),
    (("skip_n", proc ["s", "s$b", "s$e", "n"] ["pp", "pp$b", "pp$e", "$a", "$v", "$sp"] skip_nBody) : PName × Proc),
    (("take_item", proc [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("out" : Var), ("out$b" : Var), ("out$e" : Var), ("otag" : Var), ("otag$b" : Var), ("otag$e" : Var), ("ohl" : Var), ("ohl$b" : Var), ("ohl$e" : Var), ("found" : Var), ("found$b" : Var), ("found$e" : Var), ("open" : Var), ("open$b" : Var), ("open$e" : Var), ("ber" : Var)] [("hd" : Var), ("hd$b" : Var), ("hd$e" : Var), ("tp" : Var), ("tp$b" : Var), ("tp$e" : Var), ("lbp" : Var), ("lbp$b" : Var), ("lbp$e" : Var), ("lp" : Var), ("lp$b" : Var), ("lp$e" : Var), ("t" : Var), ("lb" : Var), ("hl" : Var), ("len" : Var), ("nb" : Var), ("l64" : Var), ("a" : Var), ("b" : Var), ("isopen" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] take_itemBody) : PName × Proc),
    (("zero_b", proc ["b", "b$b", "b$e"] ["$a", "$v"] zero_bBody) : PName × Proc),
    (("start_b", proc ["b", "b$b", "b$e", "buf", "buf$b", "buf$e", "cap", "grow"] ["z", "z$b", "z$e", "x", "$a", "$v"] start_bBody) : PName × Proc),
    (("take_end", proc ["s", "s$b", "s$e"] ["d", "d$b", "d$e", "l", "x", "$a", "$v"] take_endBody) : PName × Proc),
    (("add_tagged", proc ["b", "b$b", "b$e", "oc", "oc$b", "oc$e", "t"] ["tb", "num", "$a", "$v"] add_taggedBody) : PName × Proc),
    (("flush_b", proc ["b", "b$b", "b$e"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("k" : Var), ("k$b" : Var), ("k$e" : Var), ("kb" : Var), ("kb$b" : Var), ("kb$e" : Var), ("buf" : Var), ("buf$b" : Var), ("buf$e" : Var), ("x" : Var), ("start" : Var), ("o" : Var), ("p" : Var), ("len" : Var), ("ll" : Var), ("ilb" : Var), ("eb" : Var), ("i" : Var), ("l" : Var), ("$a" : Var), ("$v" : Var)] flush_bBody) : PName × Proc),
    (("add_bytes", proc ["b", "b$b", "b$e", "d", "d$b", "d$e", "len"] ["op", "op$b", "op$e", "o", "o$b", "o$e", "$a", "$v", "$sp"] add_bytesBody) : PName × Proc),
    (("take_n", proc ["s", "s$b", "s$e", "pp", "pp$b", "pp$e", "n"] ["d", "d$b", "d$e", "l", "$a", "$v"] take_nBody) : PName × Proc),
    (("take_tag", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["bp", "bp$b", "bp$e", "vp", "vp$b", "vp$e", "b", "t", "num", "v", "$a", "$v", "$sp"] take_tagBody) : PName × Proc),
    (("take_u8", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["pp", "pp$b", "pp$e", "d", "d$b", "d$e", "c", "$a", "$v", "$sp"] take_u8Body) : PName × Proc),
    (("take_sub", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "n"] ["pp", "pp$b", "pp$e", "v", "v$b", "v$e", "$a", "$v", "$sp"] take_subBody) : PName × Proc),
    (("take_be", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "k"] ["pp", "pp$b", "pp$e", "d", "d$b", "d$e", "r", "i", "c", "$a", "$v", "$sp"] take_beBody) : PName × Proc),
    (("add_u8", proc ["b", "b$b", "b$e", "v"] ["$a", "$v"] add_u8Body) : PName × Proc),
    (("add_b128", proc ["b", "b$b", "b$e", "v"] ["ll", "cp", "i", "x", "$a", "$v"] add_b128Body) : PName × Proc),
    (("add_sub", proc ["b", "b$b", "b$e", "oc", "oc$b", "oc$e", "ll", "wide"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("pp" : Var), ("pp$b" : Var), ("pp$e" : Var), ("pb" : Var), ("pb$b" : Var), ("pb$e" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("off" : Var), ("x" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] add_subBody) : PName × Proc),
    (("base_of", proc ["b", "b$b", "b$e"] ["q", "q$b", "q$e", "x", "$a", "$v"] base_ofBody) : PName × Proc),
    (("on_err", proc ["b", "b$b", "b$e"] ["s", "s$b", "s$e", "z", "z$b", "z$e", "x", "$a", "$v"] on_errBody) : PName × Proc),
    (("add_b", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "len"] ["l", "$a", "$v"] add_bBody) : PName × Proc),
    (("add_space", proc ["b", "b$b", "b$e", "od", "od$b", "od$e", "len"] ["s", "s$b", "s$e", "$a", "$v"] add_spaceBody) : PName × Proc),
    (("take_b128", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["bp", "bp$b", "bp$e", "v", "b", "go", "$a", "$v", "$sp"] take_b128Body) : PName × Proc),
    (("add_u", proc ["b", "b$b", "b$e", "v", "ll"] ["op", "op$b", "op$e", "o", "o$b", "o$e", "i", "$a", "$v", "$sp"] add_uBody) : PName × Proc),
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

/-- The harness's further assumption on the entry state (the API's
documented precondition, or room for what the harness allocates). -/
def contract : Assn := fun σ =>
  1 + 9 * σ.gv "$n" + 4096 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T866
