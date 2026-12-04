/-
  memsafe benchmark `memsafe_922`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T922Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T922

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

def out_reserveBody : Cmd :=
  WHEN (G "o_cap" - G "o_used" <? V "k") STOP

def out_nilBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= G "o_tab" + (24 * G "o_used" + 0) ;;
   ASSERT (G "o_tab$b" <=? G "o_tab" + (24 * G "o_used" + 0) &&? G "o_tab" + (24 * G "o_used" + 0) + 8 <=? G "o_tab$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "o_used" ::= G "o_used" + 1

def out_intBody : Cmd :=
  ("$v" ::= 1 ;;
   "$a" ::= G "o_tab" + (24 * G "o_used" + 0) ;;
   ASSERT (G "o_tab$b" <=? G "o_tab" + (24 * G "o_used" + 0) &&? G "o_tab" + (24 * G "o_used" + 0) + 8 <=? G "o_tab$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "v" ;;
   "$a" ::= G "o_tab" + (24 * G "o_used" + 8) ;;
   ASSERT (G "o_tab$b" <=? G "o_tab" + (24 * G "o_used" + 8) &&? G "o_tab" + (24 * G "o_used" + 8) + 8 <=? G "o_tab$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "o_used" ::= G "o_used" + 1

def out_bytesBody : Cmd :=
  CALL "malloc" [BV.add 64 (V "l") 1] ;;
  ("q" ::= G "ret_malloc" + 0 ;;
   "q$b" ::= G "ret_malloc$b" ;;
   "q$e" ::= G "ret_malloc$e") ;;
  WHEN (V "q" ==? 0) STOP ;;
  CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "p" + 0, V "p$b", V "p$e", V "l"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "q" + V "l" ;;
   ASSERT (V "q$b" <=? V "q" + V "l" &&? V "q" + V "l" + 1 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= G "o_tab" + (24 * G "o_used" + 0) ;;
   ASSERT (G "o_tab$b" <=? G "o_tab" + (24 * G "o_used" + 0) &&? G "o_tab" + (24 * G "o_used" + 0) + 8 <=? G "o_tab$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "l" ;;
   "$a" ::= G "o_tab" + (24 * G "o_used" + 8) ;;
   ASSERT (G "o_tab$b" <=? G "o_tab" + (24 * G "o_used" + 8) &&? G "o_tab" + (24 * G "o_used" + 8) + 8 <=? G "o_tab$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "q" ;;
   "$a" ::= G "o_tab" + (24 * G "o_used" + 16) ;;
   ASSERT (G "o_tab$b" <=? G "o_tab" + (24 * G "o_used" + 16) &&? G "o_tab" + (24 * G "o_used" + 16) + 8 <=? G "o_tab$e") ;;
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
  G "o_used" ::= G "o_used" + 1

def abs_startBody : Cmd :=
  IF (V "pos" >? 0) (
    G "ret_abs_start" ::= V "pos" ;;
    RET) (
    IF (V "pos" ==? 0) (
      G "ret_abs_start" ::= 1 ;;
      RET) (
      IF (V "pos" <? -V "len") (
        G "ret_abs_start" ::= 1 ;;
        RET) (
        G "ret_abs_start" ::= BV.add 64 (BV.add 64 (V "len") (BV.cast 64 (V "pos"))) 1 ;;
        RET)))

def seek_bytesBody : Cmd :=
  IF (V "l2" ==? 0) (
    (G "ret_seek_bytes" ::= V "s1" + 0 ;;
     G "ret_seek_bytes$b" ::= V "s1$b" ;;
     G "ret_seek_bytes$e" ::= V "s1$e") ;;
    RET) (
    IF (V "l1" <? V "l2") (
      (G "ret_seek_bytes" ::= 0 ;;
       G "ret_seek_bytes$b" ::= 0 ;;
       G "ret_seek_bytes$e" ::= 0) ;;
      RET) (
      "l2" ::= BV.sub 64 (V "l2") 1 ;;
      "l1" ::= BV.sub 64 (V "l1") (V "l2") ;;
      "go" ::= 1 ;;
      WHILE (V "go" ==? 1) (
        IF (V "l1" >? 0) (
          (("$a" ::= V "s2" + 0 ;;
            ASSERT (V "s2$b" <=? V "s2" + 0 &&? V "s2" + 0 + 1 <=? V "s2$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
          CALL "memchr" [V "s1" + 0, V "s1$b", V "s1$e", V "c", V "l1"] ;;
          ("at" ::= G "ret_memchr" + 0 ;;
           "at$b" ::= G "ret_memchr$b" ;;
           "at$e" ::= G "ret_memchr$e") ;;
          IF (V "at" !=? 0) (
            ("at" ::= V "at" + 1 ;;
             "at$b" ::= V "at$b" ;;
             "at$e" ::= V "at$e") ;;
            CALL "memcmp" [V "at" + 0, V "at$b", V "at$e", V "s2" + 1, V "s2$b", V "s2$e", V "l2"] ;;
            IF (G "ret_memcmp" ==? 0) (
              (G "ret_seek_bytes" ::= V "at" + (Expr.lit (-1)) ;;
               G "ret_seek_bytes$b" ::= V "at$b" ;;
               G "ret_seek_bytes$e" ::= V "at$e") ;;
              RET) (
              "l1" ::= BV.sub 64 (V "l1") (V "at" - V "s1") ;;
              "s1" ::= V "at" + 0 ;;
              "s1$b" ::= V "at$b" ;;
              "s1$e" ::= V "at$e")) (
            "go" ::= 0)) (
          "go" ::= 0)) ;;
      (G "ret_seek_bytes" ::= 0 ;;
       G "ret_seek_bytes$b" ::= 0 ;;
       G "ret_seek_bytes$e" ::= 0) ;;
      RET))

def fold_caseBody : Cmd :=
  IF (V "c" >=? 65 &&? V "c" <=? 90) (
    G "ret_fold_case" ::= V "c" + 32 ;;
    RET) (
    G "ret_fold_case" ::= V "c" ;;
    RET)

def cls_smallBody : Cmd :=
  IF (V "c" >=? 97 &&? V "c" <=? 122) (
    G "ret_cls_small" ::= 1 ;;
    RET) (
    G "ret_cls_small" ::= 0 ;;
    RET)

def cls_capitalBody : Cmd :=
  IF (V "c" >=? 65 &&? V "c" <=? 90) (
    G "ret_cls_capital" ::= 1 ;;
    RET) (
    G "ret_cls_capital" ::= 0 ;;
    RET)

def cls_letterBody : Cmd :=
  IF (V "c" >=? 97 &&? V "c" <=? 122 ||? V "c" >=? 65 &&? V "c" <=? 90) (
    G "ret_cls_letter" ::= 1 ;;
    RET) (
    G "ret_cls_letter" ::= 0 ;;
    RET)

def cls_digitBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57) (
    G "ret_cls_digit" ::= 1 ;;
    RET) (
    G "ret_cls_digit" ::= 0 ;;
    RET)

def cls_letdigBody : Cmd :=
  IF (V "c" >=? 97 &&? V "c" <=? 122 ||? V "c" >=? 65 &&? V "c" <=? 90 ||? V "c" >=? 48 &&? V "c" <=? 57) (
    G "ret_cls_letdig" ::= 1 ;;
    RET) (
    G "ret_cls_letdig" ::= 0 ;;
    RET)

def cls_controlBody : Cmd :=
  IF (V "c" <? 32 ||? V "c" ==? 127) (
    G "ret_cls_control" ::= 1 ;;
    RET) (
    G "ret_cls_control" ::= 0 ;;
    RET)

def cls_visibleBody : Cmd :=
  IF (V "c" >=? 33 &&? V "c" <=? 126) (
    G "ret_cls_visible" ::= 1 ;;
    RET) (
    G "ret_cls_visible" ::= 0 ;;
    RET)

def cls_puncBody : Cmd :=
  IF (V "c" >=? 33 &&? V "c" <=? 126 &&? !? (V "c" >=? 97 &&? V "c" <=? 122 ||? V "c" >=? 65 &&? V "c" <=? 90 ||? V "c" >=? 48 &&? V "c" <=? 57)) (
    G "ret_cls_punc" ::= 1 ;;
    RET) (
    G "ret_cls_punc" ::= 0 ;;
    RET)

def cls_blankBody : Cmd :=
  IF (V "c" ==? 32 ||? V "c" >=? 9 &&? V "c" <=? 13) (
    G "ret_cls_blank" ::= 1 ;;
    RET) (
    G "ret_cls_blank" ::= 0 ;;
    RET)

def cls_hexdigBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57 ||? V "c" >=? 97 &&? V "c" <=? 102 ||? V "c" >=? 65 &&? V "c" <=? 70) (
    G "ret_cls_hexdig" ::= 1 ;;
    RET) (
    G "ret_cls_hexdig" ::= 0 ;;
    RET)

def group_refBody : Cmd :=
  "l" ::= V "l" - 49 ;;
  WHEN (V "l" <? 0) STOP ;;
  (("$a" ::= V "st" + 36 ;;
    ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
    "lv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "lv" >=? 2147483648) ("lv" ::= V "lv" - 4294967296)) ;;
  WHEN (V "lv" <=? V "l") STOP ;;
  ("$a" ::= V "st" + 40 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  (("$a" ::= V "q" + (16 * V "l" + 8) ;;
    ASSERT (V "q$b" <=? V "q" + (16 * V "l" + 8) &&? V "q" + (16 * V "l" + 8) + 8 <=? V "q$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "x" >=? 9223372036854775808) ("x" ::= V "x" - 18446744073709551616)) ;;
  WHEN (V "x" ==? (Expr.lit (-1))) STOP ;;
  G "ret_group_ref" ::= V "l" ;;
  RET

def open_groupBody : Cmd :=
  (("$a" ::= V "st" + 36 ;;
    ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
    "level" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "level" >=? 2147483648) ("level" ::= V "level" - 4294967296)) ;;
  "level" ::= V "level" - 1 ;;
  WHILE (V "level" >=? 0) (
    ("$a" ::= V "st" + 40 ;;
     "$v" ::= 512 ;;
     ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    (("$a" ::= V "q" + (16 * V "level" + 8) ;;
      ASSERT (V "q$b" <=? V "q" + (16 * V "level" + 8) &&? V "q" + (16 * V "level" + 8) + 8 <=? V "q$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "x" >=? 9223372036854775808) ("x" ::= V "x" - 18446744073709551616)) ;;
    WHEN (V "x" ==? (Expr.lit (-1))) (
      G "ret_open_group" ::= V "level" ;;
      RET) ;;
    "level" ::= V "level" - 1) ;;
  STOP

def item_endBody : Cmd :=
  (("$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
  ("p" ::= V "p" + 1 ;;
   "p$b" ::= V "p$b" ;;
   "p$e" ::= V "p$e") ;;
  IF (V "c" ==? 37) (
    ("$a" ::= V "st" + 16 ;;
     ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
     "pe" ::= A "mem" (V "$a") ;;
     "pe$b" ::= A "mbase" (V "$a") ;;
     "pe$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "p" ==? V "pe") STOP ;;
    (G "ret_item_end" ::= V "p" + 1 ;;
     G "ret_item_end$b" ::= V "p$b" ;;
     G "ret_item_end$e" ::= V "p$e") ;;
    RET) (
    IF (V "c" ==? 91) (
      (("$a" ::= V "p" + 0 ;;
        ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
      WHEN (V "x" ==? 94) (
        "p" ::= V "p" + 1 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
      (("$a" ::= V "st" + 16 ;;
        ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
        "pe" ::= A "mem" (V "$a") ;;
        "pe$b" ::= A "mbase" (V "$a") ;;
        "pe$e" ::= A "mend" (V "$a")) ;;
       WHEN (V "p" ==? V "pe") STOP ;;
       (("$a" ::= V "p" + 0 ;;
         ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "y" >=? 128) ("y" ::= V "y" - 256)) ;;
       ("p" ::= V "p" + 1 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       WHEN (V "y" ==? 37) (
         ("$a" ::= V "st" + 16 ;;
          ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
          "pe" ::= A "mem" (V "$a") ;;
          "pe$b" ::= A "mbase" (V "$a") ;;
          "pe$e" ::= A "mend" (V "$a")) ;;
         WHEN (V "p" <? V "pe") (
           "p" ::= V "p" + 1 ;;
           "p$b" ::= V "p$b" ;;
           "p$e" ::= V "p$e"))) ;;
      (("$a" ::= V "p" + 0 ;;
        ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
      WHILE (V "x" !=? 93) (
        (("$a" ::= V "st" + 16 ;;
          ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
          "pe" ::= A "mem" (V "$a") ;;
          "pe$b" ::= A "mbase" (V "$a") ;;
          "pe$e" ::= A "mend" (V "$a")) ;;
         WHEN (V "p" ==? V "pe") STOP ;;
         (("$a" ::= V "p" + 0 ;;
           ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
           "y" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "y" >=? 128) ("y" ::= V "y" - 256)) ;;
         ("p" ::= V "p" + 1 ;;
          "p$b" ::= V "p$b" ;;
          "p$e" ::= V "p$e") ;;
         WHEN (V "y" ==? 37) (
           ("$a" ::= V "st" + 16 ;;
            ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
            "pe" ::= A "mem" (V "$a") ;;
            "pe$b" ::= A "mbase" (V "$a") ;;
            "pe$e" ::= A "mend" (V "$a")) ;;
           WHEN (V "p" <? V "pe") (
             "p" ::= V "p" + 1 ;;
             "p$b" ::= V "p$b" ;;
             "p$e" ::= V "p$e"))) ;;
        ("$a" ::= V "p" + 0 ;;
         ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
      (G "ret_item_end" ::= V "p" + 1 ;;
       G "ret_item_end$b" ::= V "p$b" ;;
       G "ret_item_end$e" ::= V "p$e") ;;
      RET) (
      (G "ret_item_end" ::= V "p" + 0 ;;
       G "ret_item_end$b" ::= V "p$b" ;;
       G "ret_item_end$e" ::= V "p$e") ;;
      RET))

def class_testBody : Cmd :=
  CALL "fold_case" [V "cl"] ;;
  "t" ::= G "ret_fold_case" ;;
  IF (V "t" ==? 97) (
    CALL "cls_letter" [V "c"] ;;
    "res" ::= G "ret_cls_letter") (
    IF (V "t" ==? 99) (
      CALL "cls_control" [V "c"] ;;
      "res" ::= G "ret_cls_control") (
      IF (V "t" ==? 100) (
        CALL "cls_digit" [V "c"] ;;
        "res" ::= G "ret_cls_digit") (
        IF (V "t" ==? 103) (
          CALL "cls_visible" [V "c"] ;;
          "res" ::= G "ret_cls_visible") (
          IF (V "t" ==? 108) (
            CALL "cls_small" [V "c"] ;;
            "res" ::= G "ret_cls_small") (
            IF (V "t" ==? 112) (
              CALL "cls_punc" [V "c"] ;;
              "res" ::= G "ret_cls_punc") (
              IF (V "t" ==? 115) (
                CALL "cls_blank" [V "c"] ;;
                "res" ::= G "ret_cls_blank") (
                IF (V "t" ==? 117) (
                  CALL "cls_capital" [V "c"] ;;
                  "res" ::= G "ret_cls_capital") (
                  IF (V "t" ==? 119) (
                    CALL "cls_letdig" [V "c"] ;;
                    "res" ::= G "ret_cls_letdig") (
                    IF (V "t" ==? 120) (
                      CALL "cls_hexdig" [V "c"] ;;
                      "res" ::= G "ret_cls_hexdig") (
                      IF (V "t" ==? 122) (
                        IF (V "c" ==? 0) ("res" ::= 1) ("res" ::= 0)) (
                        IF (V "cl" ==? V "c") (
                          G "ret_class_test" ::= 1 ;;
                          RET) (
                          G "ret_class_test" ::= 0 ;;
                          RET)))))))))))) ;;
  CALL "cls_small" [V "cl"] ;;
  IF (G "ret_cls_small" !=? 0) (
    G "ret_class_test" ::= V "res" ;;
    RET) (
    IF (V "res" ==? 0) (
      G "ret_class_test" ::= 1 ;;
      RET) (
      G "ret_class_test" ::= 0 ;;
      RET))

def set_testBody : Cmd :=
  "sig" ::= 1 ;;
  (("$a" ::= V "p" + 1 ;;
    ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
  WHEN (V "x" ==? 94) (
    "sig" ::= 0 ;;
    "p" ::= V "p" + 1 ;;
    "p$b" ::= V "p$b" ;;
    "p$e" ::= V "p$e") ;;
  ("p" ::= V "p" + 1 ;;
   "p$b" ::= V "p$b" ;;
   "p$e" ::= V "p$e") ;;
  WHILE (V "p" <? V "ec") (
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
    IF (V "x" ==? 37) (
      ("p" ::= V "p" + 1 ;;
       "p$b" ::= V "p$b" ;;
       "p$e" ::= V "p$e") ;;
      ("$a" ::= V "p" + 0 ;;
       ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * 0) ;;
      CALL "class_test" [V "c", V "y"] ;;
      WHEN (G "ret_class_test" !=? 0) (
        G "ret_set_test" ::= V "sig" ;;
        RET)) (
      (("$a" ::= V "p" + 1 ;;
        ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "y" >=? 128) ("y" ::= V "y" - 256)) ;;
      IF (V "y" ==? 45 &&? V "p" + 2 <? V "ec") (
        ("p" ::= V "p" + 2 ;;
         "p$b" ::= V "p$b" ;;
         "p$e" ::= V "p$e") ;;
        ("$a" ::= V "p" + (Expr.lit (-2)) ;;
         ASSERT (V "p$b" <=? V "p" + (Expr.lit (-2)) &&? V "p" + (Expr.lit (-2)) + 1 <=? V "p$e") ;;
         "lo" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "lo" <=? V "c") (
          ("$a" ::= V "p" + 0 ;;
           ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
           "hi" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "c" <=? V "hi") (
            G "ret_set_test" ::= V "sig" ;;
            RET))) (
        ("$a" ::= V "p" + 0 ;;
         ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "y" ==? V "c") (
          G "ret_set_test" ::= V "sig" ;;
          RET))) ;;
    "p" ::= V "p" + 1 ;;
    "p$b" ::= V "p$b" ;;
    "p$e" ::= V "p$e") ;;
  IF (V "sig" ==? 0) (
    G "ret_set_test" ::= 1 ;;
    RET) (
    G "ret_set_test" ::= 0 ;;
    RET)

def one_testBody : Cmd :=
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "se" ::= A "mem" (V "$a") ;;
   "se$b" ::= A "mbase" (V "$a") ;;
   "se$e" ::= A "mend" (V "$a")) ;;
  IF (V "se" <=? V "s") (
    G "ret_one_test" ::= 0 ;;
    RET) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
    IF (V "x" ==? 46) (
      G "ret_one_test" ::= 1 ;;
      RET) (
      IF (V "x" ==? 37) (
        ("$a" ::= V "p" + 1 ;;
         ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        CALL "class_test" [V "c", V "y"] ;;
        G "ret_one_test" ::= G "ret_class_test" ;;
        RET) (
        IF (V "x" ==? 91) (
          CALL "set_test" [V "c", V "p" + 0, V "p$b", V "p$e", V "ep" + (Expr.lit (-1)), V "ep$b", V "ep$e"] ;;
          G "ret_one_test" ::= G "ret_set_test" ;;
          RET) (
          ("$a" ::= V "p" + 0 ;;
           ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
           "y" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "y" ==? V "c") (
            G "ret_one_test" ::= 1 ;;
            RET) (
            G "ret_one_test" ::= 0 ;;
            RET)))))

def pair_spanBody : Cmd :=
  ("$a" ::= V "st" + 16 ;;
   ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
   "pe" ::= A "mem" (V "$a") ;;
   "pe$b" ::= A "mbase" (V "$a") ;;
   "pe$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "pe" - 1 <=? V "p") STOP ;;
  (("$a" ::= V "s" + 0 ;;
    ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "a" >=? 128) ("a" ::= V "a" - 256)) ;;
  (("$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "b" >=? 128) ("b" ::= V "b" - 256)) ;;
  IF (V "a" !=? V "b") (
    (G "ret_pair_span" ::= 0 ;;
     G "ret_pair_span$b" ::= 0 ;;
     G "ret_pair_span$e" ::= 0) ;;
    RET) (
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "b" >=? 128) ("b" ::= V "b" - 256)) ;;
    (("$a" ::= V "p" + 1 ;;
      ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
      "e" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "e" >=? 128) ("e" ::= V "e" - 256)) ;;
    "nest" ::= 1 ;;
    ("s" ::= V "s" + 1 ;;
     "s$b" ::= V "s$b" ;;
     "s$e" ::= V "s$e") ;;
    ("$a" ::= V "st" + 8 ;;
     ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
     "se" ::= A "mem" (V "$a") ;;
     "se$b" ::= A "mbase" (V "$a") ;;
     "se$e" ::= A "mend" (V "$a")) ;;
    WHILE (V "s" <? V "se") (
      (("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
      IF (V "x" ==? V "e") (
        "nest" ::= V "nest" - 1 ;;
        WHEN (V "nest" ==? 0) (
          (G "ret_pair_span" ::= V "s" + 1 ;;
           G "ret_pair_span$b" ::= V "s$b" ;;
           G "ret_pair_span$e" ::= V "s$e") ;;
          RET)) (
        (("$a" ::= V "s" + 0 ;;
          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "x" >=? 128) ("x" ::= V "x" - 256)) ;;
        WHEN (V "x" ==? V "b") ("nest" ::= V "nest" + 1)) ;;
      ("s" ::= V "s" + 1 ;;
       "s$b" ::= V "s$b" ;;
       "s$e" ::= V "s$e") ;;
      "$a" ::= V "st" + 8 ;;
      ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
      "se" ::= A "mem" (V "$a") ;;
      "se$b" ::= A "mbase" (V "$a") ;;
      "se$e" ::= A "mend" (V "$a"))) ;;
  G "ret_pair_span" ::= 0 ;;
  G "ret_pair_span$b" ::= 0 ;;
  G "ret_pair_span$e" ::= 0

def greedy_repBody : Cmd :=
  "i" ::= 0 ;;
  CALL "one_test" [V "st" + 0, V "st$b", V "st$e", V "s" + V "i", V "s$b", V "s$e", V "p" + 0, V "p$b", V "p$e", V "ep" + 0, V "ep$b", V "ep$e"] ;;
  WHILE (G "ret_one_test" !=? 0) (
    "i" ::= V "i" + 1 ;;
    CALL "one_test" [V "st" + 0, V "st$b", V "st$e", V "s" + V "i", V "s$b", V "s$e", V "p" + 0, V "p$b", V "p$e", V "ep" + 0, V "ep$b", V "ep$e"]) ;;
  WHILE (V "i" >=? 0) (
    CALL "walk" [V "st" + 0, V "st$b", V "st$e", V "s" + V "i", V "s$b", V "s$e", V "ep" + 1, V "ep$b", V "ep$e"] ;;
    ("res" ::= G "ret_walk" + 0 ;;
     "res$b" ::= G "ret_walk$b" ;;
     "res$e" ::= G "ret_walk$e") ;;
    WHEN (V "res" !=? 0) (
      (G "ret_greedy_rep" ::= V "res" + 0 ;;
       G "ret_greedy_rep$b" ::= V "res$b" ;;
       G "ret_greedy_rep$e" ::= V "res$e") ;;
      RET) ;;
    "i" ::= V "i" - 1) ;;
  G "ret_greedy_rep" ::= 0 ;;
  G "ret_greedy_rep$b" ::= 0 ;;
  G "ret_greedy_rep$e" ::= 0

def lazy_repBody : Cmd :=
  WHILE BExpr.tt (
    CALL "walk" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "ep" + 1, V "ep$b", V "ep$e"] ;;
    ("res" ::= G "ret_walk" + 0 ;;
     "res$b" ::= G "ret_walk$b" ;;
     "res$e" ::= G "ret_walk$e") ;;
    IF (V "res" !=? 0) (
      (G "ret_lazy_rep" ::= V "res" + 0 ;;
       G "ret_lazy_rep$b" ::= V "res$b" ;;
       G "ret_lazy_rep$e" ::= V "res$e") ;;
      RET) (
      CALL "one_test" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 0, V "p$b", V "p$e", V "ep" + 0, V "ep$b", V "ep$e"] ;;
      IF (G "ret_one_test" !=? 0) (
        "s" ::= V "s" + 1 ;;
        "s$b" ::= V "s$b" ;;
        "s$e" ::= V "s$e") (
        (G "ret_lazy_rep" ::= 0 ;;
         G "ret_lazy_rep$b" ::= 0 ;;
         G "ret_lazy_rep$e" ::= 0) ;;
        RET)))

def group_beginBody : Cmd :=
  (("$a" ::= V "st" + 36 ;;
    ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
    "level" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "level" >=? 2147483648) ("level" ::= V "level" - 4294967296)) ;;
  WHEN (V "level" >=? 32) STOP ;;
  ("$a" ::= V "st" + 40 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("$v" ::= V "s" ;;
   "$a" ::= V "q" + 16 * V "level" ;;
   ASSERT (V "q$b" <=? V "q" + 16 * V "level" &&? V "q" + 16 * V "level" + 8 <=? V "q$e") ;;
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
  ("$a" ::= V "st" + 40 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("$v" ::= V "kind" ;;
   "$a" ::= V "q" + (16 * V "level" + 8) ;;
   ASSERT (V "q$b" <=? V "q" + (16 * V "level" + 8) &&? V "q" + (16 * V "level" + 8) + 8 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "level" + 1 ;;
   "$a" ::= V "st" + 36 ;;
   ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  CALL "walk" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 0, V "p$b", V "p$e"] ;;
  ("res" ::= G "ret_walk" + 0 ;;
   "res$b" ::= G "ret_walk$b" ;;
   "res$e" ::= G "ret_walk$e") ;;
  WHEN (V "res" ==? 0) (
    (("$a" ::= V "st" + 36 ;;
      ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
      "lv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "lv" >=? 2147483648) ("lv" ::= V "lv" - 4294967296)) ;;
    "$v" ::= V "lv" - 1 ;;
    "$a" ::= V "st" + 36 ;;
    ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  (G "ret_group_begin" ::= V "res" + 0 ;;
   G "ret_group_begin$b" ::= V "res$b" ;;
   G "ret_group_begin$e" ::= V "res$e") ;;
  RET

def group_endBody : Cmd :=
  CALL "open_group" [V "st" + 0, V "st$b", V "st$e"] ;;
  "l" ::= G "ret_open_group" ;;
  ("$a" ::= V "st" + 40 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "q" + 16 * V "l" ;;
   ASSERT (V "q$b" <=? V "q" + 16 * V "l" &&? V "q" + 16 * V "l" + 8 <=? V "q$e") ;;
   "g0" ::= A "mem" (V "$a") ;;
   "g0$b" ::= A "mbase" (V "$a") ;;
   "g0$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "st" + 40 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("$v" ::= V "s" - V "g0" ;;
   "$a" ::= V "q" + (16 * V "l" + 8) ;;
   ASSERT (V "q$b" <=? V "q" + (16 * V "l" + 8) &&? V "q" + (16 * V "l" + 8) + 8 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  CALL "walk" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 0, V "p$b", V "p$e"] ;;
  ("res" ::= G "ret_walk" + 0 ;;
   "res$b" ::= G "ret_walk$b" ;;
   "res$e" ::= G "ret_walk$e") ;;
  WHEN (V "res" ==? 0) (
    ("$a" ::= V "st" + 40 ;;
     "$v" ::= 512 ;;
     ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    "$v" ::= (Expr.lit (-1)) ;;
    "$a" ::= V "q" + (16 * V "l" + 8) ;;
    ASSERT (V "q$b" <=? V "q" + (16 * V "l" + 8) &&? V "q" + (16 * V "l" + 8) + 8 <=? V "q$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  (G "ret_group_end" ::= V "res" + 0 ;;
   G "ret_group_end$b" ::= V "res$b" ;;
   G "ret_group_end$e" ::= V "res$e") ;;
  RET

def backrefBody : Cmd :=
  CALL "group_ref" [V "st" + 0, V "st$b", V "st$e", V "l"] ;;
  "l" ::= G "ret_group_ref" ;;
  ("$a" ::= V "st" + 40 ;;
   "$v" ::= 512 ;;
   ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  (("$a" ::= V "q" + (16 * V "l" + 8) ;;
    ASSERT (V "q$b" <=? V "q" + (16 * V "l" + 8) &&? V "q" + (16 * V "l" + 8) + 8 <=? V "q$e") ;;
    "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "len" >=? 9223372036854775808) ("len" ::= V "len" - 18446744073709551616)) ;;
  "len" ::= BV.cast 64 (V "len") ;;
  ("$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "se" ::= A "mem" (V "$a") ;;
   "se$b" ::= A "mbase" (V "$a") ;;
   "se$e" ::= A "mend" (V "$a")) ;;
  IF (V "len" <=? BV.cast 64 (V "se" - V "s")) (
    ("$a" ::= V "st" + 40 ;;
     "$v" ::= 512 ;;
     ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$a" ::= V "q" + 16 * V "l" ;;
     ASSERT (V "q$b" <=? V "q" + 16 * V "l" &&? V "q" + 16 * V "l" + 8 <=? V "q$e") ;;
     "g0" ::= A "mem" (V "$a") ;;
     "g0$b" ::= A "mbase" (V "$a") ;;
     "g0$e" ::= A "mend" (V "$a")) ;;
    CALL "memcmp" [V "g0" + 0, V "g0$b", V "g0$e", V "s" + 0, V "s$b", V "s$e", V "len"] ;;
    IF (G "ret_memcmp" ==? 0) (
      (G "ret_backref" ::= V "s" + V "len" ;;
       G "ret_backref$b" ::= V "s$b" ;;
       G "ret_backref$e" ::= V "s$e") ;;
      RET) (
      (G "ret_backref" ::= 0 ;;
       G "ret_backref$b" ::= 0 ;;
       G "ret_backref$e" ::= 0) ;;
      RET)) (
    (G "ret_backref" ::= 0 ;;
     G "ret_backref$b" ::= 0 ;;
     G "ret_backref$e" ::= 0) ;;
    RET)

def walkBody : Cmd :=
  (("$a" ::= V "st" + 32 ;;
    ASSERT (V "st$b" <=? V "st" + 32 &&? V "st" + 32 + 4 <=? V "st$e") ;;
    "d" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "d" >=? 2147483648) ("d" ::= V "d" - 4294967296)) ;;
  ("$v" ::= V "d" - 1 ;;
   "$a" ::= V "st" + 32 ;;
   ASSERT (V "st$b" <=? V "st" + 32 &&? V "st" + 32 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  WHEN (V "d" ==? 0) STOP ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    "go" ::= 0 ;;
    "other" ::= 0 ;;
    ("$a" ::= V "st" + 16 ;;
     ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
     "pe" ::= A "mem" (V "$a") ;;
     "pe$b" ::= A "mbase" (V "$a") ;;
     "pe$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "p" !=? V "pe") (
      (("$a" ::= V "p" + 0 ;;
        ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
      IF (V "c" ==? 40) (
        (("$a" ::= V "p" + 1 ;;
          ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
          "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c1" >=? 128) ("c1" ::= V "c1" - 256)) ;;
        IF (V "c1" ==? 41) (
          CALL "group_begin" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 2, V "p$b", V "p$e", Expr.lit (-2)]) (
          CALL "group_begin" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 1, V "p$b", V "p$e", Expr.lit (-1)]) ;;
        "s" ::= G "ret_group_begin" + 0 ;;
        "s$b" ::= G "ret_group_begin$b" ;;
        "s$e" ::= G "ret_group_begin$e") (
        IF (V "c" ==? 41) (
          CALL "group_end" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 1, V "p$b", V "p$e"] ;;
          "s" ::= G "ret_group_end" + 0 ;;
          "s$b" ::= G "ret_group_end$b" ;;
          "s$e" ::= G "ret_group_end$e") (
          IF (V "c" ==? 36) (
            ("$a" ::= V "st" + 16 ;;
             ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
             "pe" ::= A "mem" (V "$a") ;;
             "pe$b" ::= A "mbase" (V "$a") ;;
             "pe$e" ::= A "mend" (V "$a")) ;;
            IF (V "p" + 1 !=? V "pe") (
              "other" ::= 1) (
              ("$a" ::= V "st" + 8 ;;
               ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
               "se" ::= A "mem" (V "$a") ;;
               "se$b" ::= A "mbase" (V "$a") ;;
               "se$e" ::= A "mend" (V "$a")) ;;
              WHEN (V "s" !=? V "se") (
                "s" ::= 0 ;;
                "s$b" ::= 0 ;;
                "s$e" ::= 0))) (
            IF (V "c" ==? 37) (
              (("$a" ::= V "p" + 1 ;;
                ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
                "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "c1" >=? 128) ("c1" ::= V "c1" - 256)) ;;
              IF (V "c1" ==? 98) (
                CALL "pair_span" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 2, V "p$b", V "p$e"] ;;
                ("s" ::= G "ret_pair_span" + 0 ;;
                 "s$b" ::= G "ret_pair_span$b" ;;
                 "s$e" ::= G "ret_pair_span$e") ;;
                WHEN (V "s" !=? 0) (
                  ("p" ::= V "p" + 4 ;;
                   "p$b" ::= V "p$b" ;;
                   "p$e" ::= V "p$e") ;;
                  "go" ::= 1)) (
                IF (V "c1" ==? 102) (
                  ("p" ::= V "p" + 2 ;;
                   "p$b" ::= V "p$b" ;;
                   "p$e" ::= V "p$e") ;;
                  (("$a" ::= V "p" + 0 ;;
                    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
                    "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "c1" >=? 128) ("c1" ::= V "c1" - 256)) ;;
                  WHEN (V "c1" !=? 91) STOP ;;
                  CALL "item_end" [V "st" + 0, V "st$b", V "st$e", V "p" + 0, V "p$b", V "p$e"] ;;
                  ("ep" ::= G "ret_item_end" + 0 ;;
                   "ep$b" ::= G "ret_item_end$b" ;;
                   "ep$e" ::= G "ret_item_end$e") ;;
                  ("$a" ::= V "st" + 0 ;;
                   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
                   "si" ::= A "mem" (V "$a") ;;
                   "si$b" ::= A "mbase" (V "$a") ;;
                   "si$e" ::= A "mend" (V "$a")) ;;
                  IF (V "s" ==? V "si") (
                    "back" ::= 0) (
                    ("$a" ::= V "s" + (Expr.lit (-1)) ;;
                     ASSERT (V "s$b" <=? V "s" + (Expr.lit (-1)) &&? V "s" + (Expr.lit (-1)) + 1 <=? V "s$e") ;;
                     "back" ::= A "mem" (V "$a") + 256 * 0) ;;
                    WHEN (V "back" >=? 128) ("back" ::= V "back" - 256)) ;;
                  CALL "set_test" [BV.cast 8 (V "back"), V "p" + 0, V "p$b", V "p$e", V "ep" + (Expr.lit (-1)), V "ep$b", V "ep$e"] ;;
                  IF (G "ret_set_test" ==? 0) (
                    ("$a" ::= V "s" + 0 ;;
                     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                     "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
                    CALL "set_test" [V "c1", V "p" + 0, V "p$b", V "p$e", V "ep" + (Expr.lit (-1)), V "ep$b", V "ep$e"] ;;
                    IF (G "ret_set_test" !=? 0) (
                      ("p" ::= V "ep" + 0 ;;
                       "p$b" ::= V "ep$b" ;;
                       "p$e" ::= V "ep$e") ;;
                      "go" ::= 1) (
                      "s" ::= 0 ;;
                      "s$b" ::= 0 ;;
                      "s$e" ::= 0)) (
                    "s" ::= 0 ;;
                    "s$b" ::= 0 ;;
                    "s$e" ::= 0)) (
                  IF (V "c1" >=? 48 &&? V "c1" <=? 57) (
                    ("$a" ::= V "p" + 1 ;;
                     ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
                     "c1" ::= A "mem" (V "$a") + 256 * 0) ;;
                    CALL "backref" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "c1"] ;;
                    ("s" ::= G "ret_backref" + 0 ;;
                     "s$b" ::= G "ret_backref$b" ;;
                     "s$e" ::= G "ret_backref$e") ;;
                    WHEN (V "s" !=? 0) (
                      ("p" ::= V "p" + 2 ;;
                       "p$b" ::= V "p$b" ;;
                       "p$e" ::= V "p$e") ;;
                      "go" ::= 1)) (
                    "other" ::= 1)))) (
              "other" ::= 1)))) ;;
      WHEN (V "other" ==? 1) (
        CALL "item_end" [V "st" + 0, V "st$b", V "st$e", V "p" + 0, V "p$b", V "p$e"] ;;
        ("ep" ::= G "ret_item_end" + 0 ;;
         "ep$b" ::= G "ret_item_end$b" ;;
         "ep$e" ::= G "ret_item_end$e") ;;
        CALL "one_test" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 0, V "p$b", V "p$e", V "ep" + 0, V "ep$b", V "ep$e"] ;;
        IF (G "ret_one_test" ==? 0) (
          "acc" ::= 0 ;;
          (("$a" ::= V "ep" + 0 ;;
            ASSERT (V "ep$b" <=? V "ep" + 0 &&? V "ep" + 0 + 1 <=? V "ep$e") ;;
            "e" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "e" >=? 128) ("e" ::= V "e" - 256)) ;;
          IF (V "e" ==? 42) (
            "acc" ::= 1) (
            (("$a" ::= V "ep" + 0 ;;
              ASSERT (V "ep$b" <=? V "ep" + 0 &&? V "ep" + 0 + 1 <=? V "ep$e") ;;
              "e" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "e" >=? 128) ("e" ::= V "e" - 256)) ;;
            IF (V "e" ==? 63) (
              "acc" ::= 1) (
              (("$a" ::= V "ep" + 0 ;;
                ASSERT (V "ep$b" <=? V "ep" + 0 &&? V "ep" + 0 + 1 <=? V "ep$e") ;;
                "e" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "e" >=? 128) ("e" ::= V "e" - 256)) ;;
              WHEN (V "e" ==? 45) ("acc" ::= 1))) ;;
          IF (V "acc" ==? 1) (
            ("p" ::= V "ep" + 1 ;;
             "p$b" ::= V "ep$b" ;;
             "p$e" ::= V "ep$e") ;;
            "go" ::= 1) (
            "s" ::= 0 ;;
            "s$b" ::= 0 ;;
            "s$e" ::= 0)) (
          (("$a" ::= V "ep" + 0 ;;
            ASSERT (V "ep$b" <=? V "ep" + 0 &&? V "ep" + 0 + 1 <=? V "ep$e") ;;
            "e" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "e" >=? 128) ("e" ::= V "e" - 256)) ;;
          IF (V "e" ==? 63) (
            CALL "walk" [V "st" + 0, V "st$b", V "st$e", V "s" + 1, V "s$b", V "s$e", V "ep" + 1, V "ep$b", V "ep$e"] ;;
            ("res" ::= G "ret_walk" + 0 ;;
             "res$b" ::= G "ret_walk$b" ;;
             "res$e" ::= G "ret_walk$e") ;;
            IF (V "res" !=? 0) (
              "s" ::= V "res" + 0 ;;
              "s$b" ::= V "res$b" ;;
              "s$e" ::= V "res$e") (
              ("p" ::= V "ep" + 1 ;;
               "p$b" ::= V "ep$b" ;;
               "p$e" ::= V "ep$e") ;;
              "go" ::= 1)) (
            IF (V "e" ==? 43) (
              ("s" ::= V "s" + 1 ;;
               "s$b" ::= V "s$b" ;;
               "s$e" ::= V "s$e") ;;
              CALL "greedy_rep" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 0, V "p$b", V "p$e", V "ep" + 0, V "ep$b", V "ep$e"] ;;
              "s" ::= G "ret_greedy_rep" + 0 ;;
              "s$b" ::= G "ret_greedy_rep$b" ;;
              "s$e" ::= G "ret_greedy_rep$e") (
              IF (V "e" ==? 42) (
                CALL "greedy_rep" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 0, V "p$b", V "p$e", V "ep" + 0, V "ep$b", V "ep$e"] ;;
                "s" ::= G "ret_greedy_rep" + 0 ;;
                "s$b" ::= G "ret_greedy_rep$b" ;;
                "s$e" ::= G "ret_greedy_rep$e") (
                IF (V "e" ==? 45) (
                  CALL "lazy_rep" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "p" + 0, V "p$b", V "p$e", V "ep" + 0, V "ep$b", V "ep$e"] ;;
                  "s" ::= G "ret_lazy_rep" + 0 ;;
                  "s$b" ::= G "ret_lazy_rep$b" ;;
                  "s$e" ::= G "ret_lazy_rep$e") (
                  ("s" ::= V "s" + 1 ;;
                   "s$b" ::= V "s$b" ;;
                   "s$e" ::= V "s$e") ;;
                  ("p" ::= V "ep" + 0 ;;
                   "p$b" ::= V "ep$b" ;;
                   "p$e" ::= V "ep$e") ;;
                  "go" ::= 1)))))))) ;;
  (("$a" ::= V "st" + 32 ;;
    ASSERT (V "st$b" <=? V "st" + 32 &&? V "st" + 32 + 4 <=? V "st$e") ;;
    "d" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "d" >=? 2147483648) ("d" ::= V "d" - 4294967296)) ;;
  ("$v" ::= V "d" + 1 ;;
   "$a" ::= V "st" + 32 ;;
   ASSERT (V "st$b" <=? V "st" + 32 &&? V "st" + 32 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (G "ret_walk" ::= V "s" + 0 ;;
   G "ret_walk$b" ::= V "s$b" ;;
   G "ret_walk$e" ::= V "s$e") ;;
  RET

def setupBody : Cmd :=
  ("$v" ::= V "none" ;;
   "$a" ::= V "st" + 24 ;;
   ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 8 <=? V "st$e") ;;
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
  ("$v" ::= V "s" ;;
   "$a" ::= V "st" + 0 ;;
   ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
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
  ("e" ::= V "s" + V "ls" ;;
   "e$b" ::= V "s$b" ;;
   "e$e" ::= V "s$e") ;;
  ("$v" ::= V "e" ;;
   "$a" ::= V "st" + 8 ;;
   ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "e$b" ;;
   "mend"⟦V "$a"⟧ ::= V "e$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("e" ::= V "p" + V "lp" ;;
   "e$b" ::= V "p$b" ;;
   "e$e" ::= V "p$e") ;;
  "$v" ::= V "e" ;;
  "$a" ::= V "st" + 16 ;;
  ASSERT (V "st$b" <=? V "st" + 16 &&? V "st" + 16 + 8 <=? V "st$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "e$b" ;;
  "mend"⟦V "$a"⟧ ::= V "e$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def rearmBody : Cmd :=
  ("$v" ::= 200 ;;
   "$a" ::= V "st" + 32 ;;
   ASSERT (V "st$b" <=? V "st" + 32 &&? V "st" + 32 + 4 <=? V "st$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  "$v" ::= 0 ;;
  "$a" ::= V "st" + 36 ;;
  ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def group_spanBody : Cmd :=
  (("$a" ::= V "st" + 36 ;;
    ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
    "lv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "lv" >=? 2147483648) ("lv" ::= V "lv" - 4294967296)) ;;
  IF (V "lv" <=? V "i") (
    WHEN (V "i" !=? 0) STOP ;;
    ("$v" ::= V "s" ;;
     "$a" ::= V "where" + 0 ;;
     ASSERT (V "where$b" <=? V "where" + 0 &&? V "where" + 0 + 8 <=? V "where$e") ;;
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
    G "ret_group_span" ::= V "e" - V "s" ;;
    RET) (
    ("$a" ::= V "st" + 40 ;;
     "$v" ::= 512 ;;
     ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    (("$a" ::= V "q" + (16 * V "i" + 8) ;;
      ASSERT (V "q$b" <=? V "q" + (16 * V "i" + 8) &&? V "q" + (16 * V "i" + 8) + 8 <=? V "q$e") ;;
      "glen" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "glen" >=? 9223372036854775808) ("glen" ::= V "glen" - 18446744073709551616)) ;;
    ("$a" ::= V "st" + 40 ;;
     "$v" ::= 512 ;;
     ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$a" ::= V "q" + 16 * V "i" ;;
     ASSERT (V "q$b" <=? V "q" + 16 * V "i" &&? V "q" + 16 * V "i" + 8 <=? V "q$e") ;;
     "g0" ::= A "mem" (V "$a") ;;
     "g0$b" ::= A "mbase" (V "$a") ;;
     "g0$e" ::= A "mend" (V "$a")) ;;
    ("$v" ::= V "g0" ;;
     "$a" ::= V "where" + 0 ;;
     ASSERT (V "where$b" <=? V "where" + 0 &&? V "where" + 0 + 8 <=? V "where$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "g0$b" ;;
     "mend"⟦V "$a"⟧ ::= V "g0$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    IF (V "glen" ==? (Expr.lit (-1))) (
      STOP) (
      WHEN (V "glen" ==? (Expr.lit (-2))) (
        ("$a" ::= V "st" + 40 ;;
         "$v" ::= 512 ;;
         ASSERT (V "$v" >=? 0 &&? V "st$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "st$e") ;;
         "q" ::= V "$a" ;;
         "q$b" ::= V "$a" ;;
         "q$e" ::= V "$a" + V "$v") ;;
        ("$a" ::= V "q" + 16 * V "i" ;;
         ASSERT (V "q$b" <=? V "q" + 16 * V "i" &&? V "q" + 16 * V "i" + 8 <=? V "q$e") ;;
         "g0" ::= A "mem" (V "$a") ;;
         "g0$b" ::= A "mbase" (V "$a") ;;
         "g0$e" ::= A "mend" (V "$a")) ;;
        ("$a" ::= V "st" + 0 ;;
         ASSERT (V "st$b" <=? V "st" + 0 &&? V "st" + 0 + 8 <=? V "st$e") ;;
         "si" ::= A "mem" (V "$a") ;;
         "si$b" ::= A "mbase" (V "$a") ;;
         "si$e" ::= A "mend" (V "$a")) ;;
        CALL "out_int" [V "g0" - V "si" + 1])) ;;
    G "ret_group_span" ::= V "glen" ;;
    RET)

def emit_groupBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("where" ::= G "ret_alloca" + 0 ;;
    "where$b" ::= G "ret_alloca$b" ;;
    "where$e" ::= G "ret_alloca$e") ;;
   CALL "group_span" [V "st" + 0, V "st$b", V "st$e", V "i", V "s" + 0, V "s$b", V "s$e", V "e" + 0, V "e$b", V "e$e", V "where" + 0, V "where$b", V "where$e"] ;;
   "l" ::= G "ret_group_span" ;;
   WHEN (V "l" !=? (Expr.lit (-2))) (
     ("$a" ::= V "where" + 0 ;;
      ASSERT (V "where$b" <=? V "where" + 0 &&? V "where" + 0 + 8 <=? V "where$e") ;;
      "g0" ::= A "mem" (V "$a") ;;
      "g0$b" ::= A "mbase" (V "$a") ;;
      "g0$e" ::= A "mend" (V "$a")) ;;
     CALL "out_bytes" [V "g0" + 0, V "g0$b", V "g0$e", BV.cast 64 (V "l")])) ;;
  G "stk_top" ::= V "$sp"

def emit_groupsBody : Cmd :=
  (("$a" ::= V "st" + 36 ;;
    ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
    "lv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "lv" >=? 2147483648) ("lv" ::= V "lv" - 4294967296)) ;;
  IF (V "lv" ==? 0 &&? V "s" !=? 0) (
    "nl" ::= 1) (
    ("$a" ::= V "st" + 36 ;;
     ASSERT (V "st$b" <=? V "st" + 36 &&? V "st" + 36 + 4 <=? V "st$e") ;;
     "nl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "nl" >=? 2147483648) ("nl" ::= V "nl" - 4294967296)) ;;
  CALL "out_reserve" [V "nl"] ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "nl") (
    CALL "emit_group" [V "st" + 0, V "st$b", V "st$e", V "i", V "s" + 0, V "s$b", V "s$e", V "e" + 0, V "e$b", V "e$e"] ;;
    "i" ::= V "i" + 1) ;;
  G "ret_emit_groups" ::= V "nl" ;;
  RET

def scan_setBody : Cmd :=
  "i" ::= 0 ;;
  ("$a" ::= V "s" + V "i" ;;
   ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "c" !=? 0) (
    "j" ::= 0 ;;
    ("$a" ::= V "acc" + V "j" ;;
     ASSERT (V "acc$b" <=? V "acc" + V "j" &&? V "acc" + V "j" + 1 <=? V "acc$e") ;;
     "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHILE (V "a" !=? 0) (
      WHEN (V "a" ==? V "c") (
        (G "ret_scan_set" ::= V "s" + V "i" ;;
         G "ret_scan_set$b" ::= V "s$b" ;;
         G "ret_scan_set$e" ::= V "s$e") ;;
        RET) ;;
      "j" ::= V "j" + 1 ;;
      "$a" ::= V "acc" + V "j" ;;
      ASSERT (V "acc$b" <=? V "acc" + V "j" &&? V "acc" + V "j" + 1 <=? V "acc$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
    "i" ::= V "i" + 1 ;;
    "$a" ::= V "s" + V "i" ;;
    ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_scan_set" ::= 0 ;;
  G "ret_scan_set$b" ::= 0 ;;
  G "ret_scan_set$e" ::= 0

def is_literalBody : Cmd :=
  "at" ::= 0 ;;
  (CALL "scan_set" [V "p" + V "at", V "p$b", V "p$e", G "g_meta" + 0, G "g_meta$b", G "g_meta$e"] ;;
   WHEN (G "ret_scan_set" !=? 0) (
     G "ret_is_literal" ::= 0 ;;
     RET) ;;
   CALL "strlen" [V "p" + V "at", V "p$b", V "p$e"] ;;
   "at" ::= BV.add 64 (BV.add 64 (V "at") (G "ret_strlen")) 1) ;;
  WHILE (V "at" <=? V "l") (
    CALL "scan_set" [V "p" + V "at", V "p$b", V "p$e", G "g_meta" + 0, G "g_meta$b", G "g_meta$e"] ;;
    WHEN (G "ret_scan_set" !=? 0) (
      G "ret_is_literal" ::= 0 ;;
      RET) ;;
    CALL "strlen" [V "p" + V "at", V "p$b", V "p$e"] ;;
    "at" ::= BV.add 64 (BV.add 64 (V "at") (G "ret_strlen")) 1) ;;
  G "ret_is_literal" ::= 1 ;;
  RET

def search_coreBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "abs_start" [V "init", V "ls"] ;;
   "init" ::= BV.sub 64 (G "ret_abs_start") 1 ;;
   WHEN (V "ls" <? V "init") (
     CALL "out_nil" [] ;;
     G "ret_search_core" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "lit" ::= 0 ;;
   WHEN (V "want_pos" !=? 0) (
     IF (V "plain" !=? 0) (
       "lit" ::= 1) (
       CALL "is_literal" [V "p" + 0, V "p$b", V "p$e", V "lp"] ;;
       WHEN (G "ret_is_literal" !=? 0) ("lit" ::= 1))) ;;
   IF (V "lit" ==? 1) (
     CALL "seek_bytes" [V "s" + V "init", V "s$b", V "s$e", BV.sub 64 (V "ls") (V "init"), V "p" + 0, V "p$b", V "p$e", V "lp"] ;;
     ("s2" ::= G "ret_seek_bytes" + 0 ;;
      "s2$b" ::= G "ret_seek_bytes$b" ;;
      "s2$e" ::= G "ret_seek_bytes$e") ;;
     WHEN (V "s2" !=? 0) (
       CALL "out_int" [V "s2" - V "s" + 1] ;;
       CALL "out_int" [V "s2" - V "s" + V "lp"] ;;
       G "ret_search_core" ::= 2 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) (
     ("s1" ::= V "s" + V "init" ;;
      "s1$b" ::= V "s$b" ;;
      "s1$e" ::= V "s$e") ;;
     (("$a" ::= V "p" + 0 ;;
       ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
     IF (V "c" ==? 94) ("pinned" ::= 1) ("pinned" ::= 0) ;;
     WHEN (V "pinned" !=? 0) (
       ("p" ::= V "p" + 1 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       "lp" ::= BV.sub 64 (V "lp") 1) ;;
     CALL "alloca" [552] ;;
     ("st" ::= G "ret_alloca" + 0 ;;
      "st$b" ::= G "ret_alloca$b" ;;
      "st$e" ::= G "ret_alloca$e") ;;
     CALL "setup" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "ls", V "p" + 0, V "p$b", V "p$e", V "lp"] ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       CALL "rearm" [V "st" + 0, V "st$b", V "st$e"] ;;
       CALL "walk" [V "st" + 0, V "st$b", V "st$e", V "s1" + 0, V "s1$b", V "s1$e", V "p" + 0, V "p$b", V "p$e"] ;;
       ("res" ::= G "ret_walk" + 0 ;;
        "res$b" ::= G "ret_walk$b" ;;
        "res$e" ::= G "ret_walk$e") ;;
       WHEN (V "res" !=? 0) (
         IF (V "want_pos" !=? 0) (
           CALL "out_int" [V "s1" - V "s" + 1] ;;
           CALL "out_int" [V "res" - V "s"] ;;
           CALL "emit_groups" [V "st" + 0, V "st$b", V "st$e", 0, 0, 0, 0, 0, 0] ;;
           G "ret_search_core" ::= G "ret_emit_groups" + 2 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) (
           CALL "emit_groups" [V "st" + 0, V "st$b", V "st$e", V "s1" + 0, V "s1$b", V "s1$e", V "res" + 0, V "res$b", V "res$e"] ;;
           G "ret_search_core" ::= G "ret_emit_groups" ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) ;;
       ("was" ::= V "s1" + 0 ;;
        "was$b" ::= V "s1$b" ;;
        "was$e" ::= V "s1$e") ;;
       ("s1" ::= V "s1" + 1 ;;
        "s1$b" ::= V "s1$b" ;;
        "s1$e" ::= V "s1$e") ;;
       ("$a" ::= V "st" + 8 ;;
        ASSERT (V "st$b" <=? V "st" + 8 &&? V "st" + 8 + 8 <=? V "st$e") ;;
        "se" ::= A "mem" (V "$a") ;;
        "se$b" ::= A "mbase" (V "$a") ;;
        "se$e" ::= A "mend" (V "$a")) ;;
       IF (V "was" <? V "se" &&? V "pinned" ==? 0) SKIP ("go" ::= 0))) ;;
   CALL "out_nil" [] ;;
   G "ret_search_core" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def search_firstBody : Cmd :=
  CALL "search_core" [V "s" + 0, V "s$b", V "s$e", V "ls", V "p" + 0, V "p$b", V "p$e", V "lp", V "init", V "plain", 1] ;;
  G "ret_search_first" ::= G "ret_search_core" ;;
  RET

def search_groupsBody : Cmd :=
  CALL "search_core" [V "s" + 0, V "s$b", V "s$e", V "ls", V "p" + 0, V "p$b", V "p$e", V "lp", V "init", 0, 0] ;;
  G "ret_search_groups" ::= G "ret_search_core" ;;
  RET

def iter_startBody : Cmd :=
  CALL "abs_start" [V "init", V "ls"] ;;
  "init" ::= BV.sub 64 (G "ret_abs_start") 1 ;;
  CALL "malloc" [576] ;;
  ("gm" ::= G "ret_malloc" + 0 ;;
   "gm$b" ::= G "ret_malloc$b" ;;
   "gm$e" ::= G "ret_malloc$e") ;;
  WHEN (V "gm" ==? 0) STOP ;;
  WHEN (V "ls" <? V "init") ("init" ::= BV.add 64 (V "ls") 1) ;;
  ("st" ::= V "gm" + 24 ;;
   "st$b" ::= V "gm$b" ;;
   "st$e" ::= V "gm$e") ;;
  CALL "setup" [V "st" + 0, V "st$b", V "st$e", V "s" + 0, V "s$b", V "s$e", V "ls", V "p" + 0, V "p$b", V "p$e", V "lp"] ;;
  ("t" ::= V "s" + V "init" ;;
   "t$b" ::= V "s$b" ;;
   "t$e" ::= V "s$e") ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "gm" + 0 ;;
   ASSERT (V "gm$b" <=? V "gm" + 0 &&? V "gm" + 0 + 8 <=? V "gm$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
   "mend"⟦V "$a"⟧ ::= V "t$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "gm" + 8 ;;
   ASSERT (V "gm$b" <=? V "gm" + 8 &&? V "gm" + 8 + 8 <=? V "gm$e") ;;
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
  ("$v" ::= V "none" ;;
   "$a" ::= V "gm" + 16 ;;
   ASSERT (V "gm$b" <=? V "gm" + 16 &&? V "gm" + 16 + 8 <=? V "gm$e") ;;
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
  (G "ret_iter_start" ::= V "gm" + 0 ;;
   G "ret_iter_start$b" ::= V "gm$b" ;;
   G "ret_iter_start$e" ::= V "gm$e") ;;
  RET

def iter_stepBody : Cmd :=
  ("st" ::= V "gm" + 24 ;;
   "st$b" ::= V "gm$b" ;;
   "st$e" ::= V "gm$e") ;;
  ("$v" ::= V "none" ;;
   "$a" ::= V "st" + 24 ;;
   ASSERT (V "st$b" <=? V "st" + 24 &&? V "st" + 24 + 8 <=? V "st$e") ;;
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
  ("$a" ::= V "gm" + 0 ;;
   ASSERT (V "gm$b" <=? V "gm" + 0 &&? V "gm" + 0 + 8 <=? V "gm$e") ;;
   "src" ::= A "mem" (V "$a") ;;
   "src$b" ::= A "mbase" (V "$a") ;;
   "src$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "gm" + (24 + 8) ;;
   ASSERT (V "gm$b" <=? V "gm" + (24 + 8) &&? V "gm" + (24 + 8) + 8 <=? V "gm$e") ;;
   "se" ::= A "mem" (V "$a") ;;
   "se$b" ::= A "mbase" (V "$a") ;;
   "se$e" ::= A "mend" (V "$a")) ;;
  WHILE (V "src" <=? V "se") (
    CALL "rearm" [V "st" + 0, V "st$b", V "st$e"] ;;
    ("$a" ::= V "gm" + 8 ;;
     ASSERT (V "gm$b" <=? V "gm" + 8 &&? V "gm" + 8 + 8 <=? V "gm$e") ;;
     "pp" ::= A "mem" (V "$a") ;;
     "pp$b" ::= A "mbase" (V "$a") ;;
     "pp$e" ::= A "mend" (V "$a")) ;;
    CALL "walk" [V "st" + 0, V "st$b", V "st$e", V "src" + 0, V "src$b", V "src$e", V "pp" + 0, V "pp$b", V "pp$e"] ;;
    ("e" ::= G "ret_walk" + 0 ;;
     "e$b" ::= G "ret_walk$b" ;;
     "e$e" ::= G "ret_walk$e") ;;
    WHEN (V "e" !=? 0) (
      ("$a" ::= V "gm" + 16 ;;
       ASSERT (V "gm$b" <=? V "gm" + 16 &&? V "gm" + 16 + 8 <=? V "gm$e") ;;
       "lm" ::= A "mem" (V "$a") ;;
       "lm$b" ::= A "mbase" (V "$a") ;;
       "lm$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "e" !=? V "lm") (
        ("$v" ::= V "e" ;;
         "$a" ::= V "gm" + 16 ;;
         ASSERT (V "gm$b" <=? V "gm" + 16 &&? V "gm" + 16 + 8 <=? V "gm$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "e$b" ;;
         "mend"⟦V "$a"⟧ ::= V "e$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        ("$v" ::= V "e" ;;
         "$a" ::= V "gm" + 0 ;;
         ASSERT (V "gm$b" <=? V "gm" + 0 &&? V "gm" + 0 + 8 <=? V "gm$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "e$b" ;;
         "mend"⟦V "$a"⟧ ::= V "e$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        CALL "emit_groups" [V "st" + 0, V "st$b", V "st$e", V "src" + 0, V "src$b", V "src$e", V "e" + 0, V "e$b", V "e$e"] ;;
        G "ret_iter_step" ::= G "ret_emit_groups" ;;
        RET)) ;;
    ("src" ::= V "src" + 1 ;;
     "src$b" ::= V "src$b" ;;
     "src$e" ::= V "src$e") ;;
    "$a" ::= V "gm" + (24 + 8) ;;
    ASSERT (V "gm$b" <=? V "gm" + (24 + 8) &&? V "gm" + (24 + 8) + 8 <=? V "gm$e") ;;
    "se" ::= A "mem" (V "$a") ;;
    "se$b" ::= A "mbase" (V "$a") ;;
    "se$e" ::= A "mend" (V "$a")) ;;
  G "ret_iter_step" ::= 0 ;;
  RET

def mainBody : Cmd :=
  (G "$in" ::= 1 ;;
   G "$in$b" ::= 1 ;;
   G "$in$e" ::= 1 + G "$n" ;;
   G "heap_top" ::= (1 + G "$n" + 16) / 16 * 16 ;;
   G "stk_top" ::= G "mem_cap") ;;
  (CALL "galloc" [11] ;;
   (G "g_meta" ::= G "ret_galloc" + 0 ;;
    G "g_meta$b" ::= G "ret_galloc$b" ;;
    G "g_meta$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 94 ;;
    "$a" ::= G "g_meta" + 0 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 0 &&? G "g_meta" + 0 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 36 ;;
    "$a" ::= G "g_meta" + 1 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 1 &&? G "g_meta" + 1 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 42 ;;
    "$a" ::= G "g_meta" + 2 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 2 &&? G "g_meta" + 2 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 43 ;;
    "$a" ::= G "g_meta" + 3 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 3 &&? G "g_meta" + 3 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 63 ;;
    "$a" ::= G "g_meta" + 4 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 4 &&? G "g_meta" + 4 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 46 ;;
    "$a" ::= G "g_meta" + 5 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 5 &&? G "g_meta" + 5 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 40 ;;
    "$a" ::= G "g_meta" + 6 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 6 &&? G "g_meta" + 6 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 91 ;;
    "$a" ::= G "g_meta" + 7 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 7 &&? G "g_meta" + 7 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 37 ;;
    "$a" ::= G "g_meta" + 8 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 8 &&? G "g_meta" + 8 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 45 ;;
    "$a" ::= G "g_meta" + 9 ;;
    ASSERT (G "g_meta$b" <=? G "g_meta" + 9 &&? G "g_meta" + 9 + 1 <=? G "g_meta$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" >? 2) (
    G "h_off" ::= 2 ;;
    G "h_avail" ::= G "$n" - 2) (
    G "h_off" ::= G "$n" ;;
    G "h_avail" ::= 0) ;;
  IF (G "$n" >? 0) (
    "$a" ::= G "$in" + 0 ;;
    ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
    G "h_k" ::= A "mem" (V "$a") + 256 * 0) (
    G "h_k" ::= 0) ;;
  WHEN (G "h_avail" <? G "h_k") (G "h_k" ::= G "h_avail") ;;
  G "h_ls" ::= G "h_k" ;;
  G "h_lp" ::= G "h_avail" - G "h_k" ;;
  (CALL "malloc" [24 * 128] ;;
   (G "o_tab" ::= G "ret_malloc" + 0 ;;
    G "o_tab$b" ::= G "ret_malloc$b" ;;
    G "o_tab$e" ::= G "ret_malloc$e") ;;
   WHEN (G "o_tab" ==? 0) STOP ;;
   G "o_cap" ::= 128 ;;
   G "o_used" ::= 0) ;;
  (CALL "malloc" [BV.add 64 (G "h_ls") 1] ;;
   (G "h_s" ::= G "ret_malloc" + 0 ;;
    G "h_s$b" ::= G "ret_malloc$b" ;;
    G "h_s$e" ::= G "ret_malloc$e") ;;
   WHEN (G "h_s" ==? 0) STOP ;;
   CALL "memcpy" [G "h_s" + 0, G "h_s$b", G "h_s$e", G "$in" + G "h_off", G "$in$b", G "$in$e", G "h_ls"] ;;
   "$v" ::= 0 ;;
   "$a" ::= G "h_s" + G "h_ls" ;;
   ASSERT (G "h_s$b" <=? G "h_s" + G "h_ls" &&? G "h_s" + G "h_ls" + 1 <=? G "h_s$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (CALL "malloc" [BV.add 64 (G "h_lp") 1] ;;
   (G "h_p" ::= G "ret_malloc" + 0 ;;
    G "h_p$b" ::= G "ret_malloc$b" ;;
    G "h_p$e" ::= G "ret_malloc$e") ;;
   WHEN (G "h_p" ==? 0) STOP ;;
   CALL "memcpy" [G "h_p" + 0, G "h_p$b", G "h_p$e", G "$in" + (G "h_off" + G "h_ls"), G "$in$b", G "$in$e", G "h_lp"] ;;
   "$v" ::= 0 ;;
   "$a" ::= G "h_p" + G "h_lp" ;;
   ASSERT (G "h_p$b" <=? G "h_p" + G "h_lp" &&? G "h_p" + G "h_lp" + 1 <=? G "h_p$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  IF (G "$n" >? 1) (
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     G "h_i" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (G "h_i" >=? 128) (G "h_i" ::= G "h_i" - 256)) (
    G "h_i" ::= 1) ;;
  CALL "iter_start" [G "h_s" + 0, G "h_s$b", G "h_s$e", G "h_ls", G "h_p" + 0, G "h_p$b", G "h_p$e", G "h_lp", G "h_i"] ;;
  (G "h_gm" ::= G "ret_iter_start" + 0 ;;
   G "h_gm$b" ::= G "ret_iter_start$b" ;;
   G "h_gm$e" ::= G "ret_iter_start$e") ;;
  G "h_go" ::= 1 ;;
  G "h_count" ::= 0 ;;
  WHEN (G "h_go" ==? 1) (
    CALL "iter_step" [G "h_gm" + 0, G "h_gm$b", G "h_gm$e"] ;;
    G "h_c0" ::= G "ret_iter_step" ;;
    G "h_count" ::= G "h_count" + 1 ;;
    WHEN (G "ret_iter_step" ==? 0) (G "h_go" ::= 0)) ;;
  WHEN (G "h_go" ==? 1) (
    CALL "iter_step" [G "h_gm" + 0, G "h_gm$b", G "h_gm$e"] ;;
    G "h_c1" ::= G "ret_iter_step" ;;
    G "h_count" ::= G "h_count" + 1 ;;
    WHEN (G "ret_iter_step" ==? 0) (G "h_go" ::= 0)) ;;
  WHEN (G "h_go" ==? 1) (
    CALL "iter_step" [G "h_gm" + 0, G "h_gm$b", G "h_gm$e"] ;;
    G "h_c2" ::= G "ret_iter_step" ;;
    G "h_count" ::= G "h_count" + 1 ;;
    WHEN (G "ret_iter_step" ==? 0) (G "h_go" ::= 0)) ;;
  WHEN (G "h_go" ==? 1) (
    CALL "iter_step" [G "h_gm" + 0, G "h_gm$b", G "h_gm$e"] ;;
    G "h_c3" ::= G "ret_iter_step" ;;
    G "h_count" ::= G "h_count" + 1 ;;
    WHEN (G "ret_iter_step" ==? 0) (G "h_go" ::= 0)) ;;
  SKIP

/-- An iterator over the successive matches of a pattern, over the matcher of
the library code: a start routine allocates the iterator state and a step
routine returns the groups of the next match, never an empty match at the end
of the previous one, or nothing at the end. The harness reads the input's
first byte `k` and its second byte, signed, as the start position (1 if the
input is shorter), splits the rest into a subject of `k` bytes (fewer if the
input is shorter) and the pattern, both copied into exact-size
NUL-terminated heap strings, starts the iterator and steps it up to
`STEPS` times, stopping after a step that returns nothing.

Iterator state, 576 bytes: current position 0, pattern 8, end of the last
match 16, then a scan state of the library code at 24 (552 bytes). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("o_tab" : GVar), ("o_tab$b" : GVar), ("o_tab$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("ret_seek_bytes" : GVar), ("ret_seek_bytes$b" : GVar), ("ret_seek_bytes$e" : GVar), ("o_cap" : GVar), ("o_used" : GVar), ("h_off" : GVar), ("h_avail" : GVar), ("h_k" : GVar), ("h_ls" : GVar), ("h_lp" : GVar), ("h_i" : GVar), ("h_j" : GVar), ("h_x" : GVar), ("h_count" : GVar), ("ret_abs_start" : GVar), ("ret_fold_case" : GVar), ("ret_cls_small" : GVar), ("ret_cls_capital" : GVar), ("ret_cls_letter" : GVar), ("ret_cls_digit" : GVar), ("ret_cls_letdig" : GVar), ("ret_cls_control" : GVar), ("ret_cls_visible" : GVar), ("ret_cls_punc" : GVar), ("ret_cls_blank" : GVar), ("ret_cls_hexdig" : GVar), ("ret_group_ref" : GVar), ("ret_open_group" : GVar), ("ret_class_test" : GVar), ("ret_set_test" : GVar), ("ret_one_test" : GVar), ("ret_group_span" : GVar), ("ret_emit_groups" : GVar), ("ret_is_literal" : GVar), ("ret_search_core" : GVar), ("ret_search_first" : GVar), ("ret_search_groups" : GVar), ("g_meta" : GVar), ("g_meta$b" : GVar), ("g_meta$e" : GVar), ("ret_item_end" : GVar), ("ret_item_end$b" : GVar), ("ret_item_end$e" : GVar), ("ret_pair_span" : GVar), ("ret_pair_span$b" : GVar), ("ret_pair_span$e" : GVar), ("ret_greedy_rep" : GVar), ("ret_greedy_rep$b" : GVar), ("ret_greedy_rep$e" : GVar), ("ret_lazy_rep" : GVar), ("ret_lazy_rep$b" : GVar), ("ret_lazy_rep$e" : GVar), ("ret_group_begin" : GVar), ("ret_group_begin$b" : GVar), ("ret_group_begin$e" : GVar), ("ret_group_end" : GVar), ("ret_group_end$b" : GVar), ("ret_group_end$e" : GVar), ("ret_backref" : GVar), ("ret_backref$b" : GVar), ("ret_backref$e" : GVar), ("ret_walk" : GVar), ("ret_walk$b" : GVar), ("ret_walk$e" : GVar), ("ret_scan_set" : GVar), ("ret_scan_set$b" : GVar), ("ret_scan_set$e" : GVar), ("ret_iter_step" : GVar), ("h_go" : GVar), ("h_c0" : GVar), ("h_c1" : GVar), ("h_c2" : GVar), ("h_c3" : GVar), ("ret_iter_start" : GVar), ("ret_iter_start$b" : GVar), ("ret_iter_start$e" : GVar), ("h_gm" : GVar), ("h_gm$b" : GVar), ("h_gm$e" : GVar)]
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
    (("out_reserve", proc ["k"] ["$a", "$v"] out_reserveBody) : PName × Proc),
    (("out_nil", proc [] ["$a", "$v"] out_nilBody) : PName × Proc),
    (("out_int", proc ["v"] ["$a", "$v"] out_intBody) : PName × Proc),
    (("out_bytes", proc ["p", "p$b", "p$e", "l"] ["q", "q$b", "q$e", "$a", "$v"] out_bytesBody) : PName × Proc),
    (("abs_start", proc ["pos", "len"] ["$a", "$v"] abs_startBody) : PName × Proc),
    (("seek_bytes", proc ["s1", "s1$b", "s1$e", "l1", "s2", "s2$b", "s2$e", "l2"] ["c", "go", "at", "at$b", "at$e", "$a", "$v"] seek_bytesBody) : PName × Proc),
    (("fold_case", proc ["c"] ["$a", "$v"] fold_caseBody) : PName × Proc),
    (("cls_small", proc ["c"] ["$a", "$v"] cls_smallBody) : PName × Proc),
    (("cls_capital", proc ["c"] ["$a", "$v"] cls_capitalBody) : PName × Proc),
    (("cls_letter", proc ["c"] ["$a", "$v"] cls_letterBody) : PName × Proc),
    (("cls_digit", proc ["c"] ["$a", "$v"] cls_digitBody) : PName × Proc),
    (("cls_letdig", proc ["c"] ["$a", "$v"] cls_letdigBody) : PName × Proc),
    (("cls_control", proc ["c"] ["$a", "$v"] cls_controlBody) : PName × Proc),
    (("cls_visible", proc ["c"] ["$a", "$v"] cls_visibleBody) : PName × Proc),
    (("cls_punc", proc ["c"] ["$a", "$v"] cls_puncBody) : PName × Proc),
    (("cls_blank", proc ["c"] ["$a", "$v"] cls_blankBody) : PName × Proc),
    (("cls_hexdig", proc ["c"] ["$a", "$v"] cls_hexdigBody) : PName × Proc),
    (("group_ref", proc ["st", "st$b", "st$e", "l"] ["lv", "x", "q", "q$b", "q$e", "$a", "$v"] group_refBody) : PName × Proc),
    (("open_group", proc ["st", "st$b", "st$e"] ["level", "x", "q", "q$b", "q$e", "$a", "$v"] open_groupBody) : PName × Proc),
    (("item_end", proc ["st", "st$b", "st$e", "p", "p$b", "p$e"] ["c", "x", "y", "pe", "pe$b", "pe$e", "$a", "$v"] item_endBody) : PName × Proc),
    (("class_test", proc ["c", "cl"] ["t", "res", "$a", "$v"] class_testBody) : PName × Proc),
    (("set_test", proc ["c", "p", "p$b", "p$e", "ec", "ec$b", "ec$e"] ["sig", "x", "y", "lo", "hi", "$a", "$v"] set_testBody) : PName × Proc),
    (("one_test", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "p", "p$b", "p$e", "ep", "ep$b", "ep$e"] ["c", "x", "y", "se", "se$b", "se$e", "$a", "$v"] one_testBody) : PName × Proc),
    (("pair_span", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "p", "p$b", "p$e"] ["a", "b", "e", "nest", "x", "pe", "pe$b", "pe$e", "se", "se$b", "se$e", "$a", "$v"] pair_spanBody) : PName × Proc),
    (("greedy_rep", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "p", "p$b", "p$e", "ep", "ep$b", "ep$e"] ["i", "res", "res$b", "res$e", "$a", "$v"] greedy_repBody) : PName × Proc),
    (("lazy_rep", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "p", "p$b", "p$e", "ep", "ep$b", "ep$e"] ["res", "res$b", "res$e", "$a", "$v"] lazy_repBody) : PName × Proc),
    (("group_begin", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "p", "p$b", "p$e", "kind"] ["level", "lv", "q", "q$b", "q$e", "res", "res$b", "res$e", "$a", "$v"] group_beginBody) : PName × Proc),
    (("group_end", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "p", "p$b", "p$e"] ["l", "q", "q$b", "q$e", "g0", "g0$b", "g0$e", "res", "res$b", "res$e", "$a", "$v"] group_endBody) : PName × Proc),
    (("backref", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "l"] ["len", "q", "q$b", "q$e", "se", "se$b", "se$e", "g0", "g0$b", "g0$e", "$a", "$v"] backrefBody) : PName × Proc),
    (("walk", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "p", "p$b", "p$e"] [("d" : Var), ("c" : Var), ("c1" : Var), ("go" : Var), ("other" : Var), ("acc" : Var), ("e" : Var), ("back" : Var), ("pe" : Var), ("pe$b" : Var), ("pe$e" : Var), ("se" : Var), ("se$b" : Var), ("se$e" : Var), ("si" : Var), ("si$b" : Var), ("si$e" : Var), ("ep" : Var), ("ep$b" : Var), ("ep$e" : Var), ("res" : Var), ("res$b" : Var), ("res$e" : Var), ("$a" : Var), ("$v" : Var)] walkBody) : PName × Proc),
    (("setup", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "ls", "p", "p$b", "p$e", "lp"] ["none", "none$b", "none$e", "e", "e$b", "e$e", "$a", "$v"] setupBody) : PName × Proc),
    (("rearm", proc ["st", "st$b", "st$e"] ["$a", "$v"] rearmBody) : PName × Proc),
    (("group_span", proc ["st", "st$b", "st$e", "i", "s", "s$b", "s$e", "e", "e$b", "e$e", "where", "where$b", "where$e"] ["lv", "glen", "q", "q$b", "q$e", "g0", "g0$b", "g0$e", "si", "si$b", "si$e", "$a", "$v"] group_spanBody) : PName × Proc),
    (("emit_group", proc ["st", "st$b", "st$e", "i", "s", "s$b", "s$e", "e", "e$b", "e$e"] ["l", "where", "where$b", "where$e", "g0", "g0$b", "g0$e", "$a", "$v", "$sp"] emit_groupBody) : PName × Proc),
    (("emit_groups", proc ["st", "st$b", "st$e", "s", "s$b", "s$e", "e", "e$b", "e$e"] ["lv", "nl", "i", "$a", "$v"] emit_groupsBody) : PName × Proc),
    (("scan_set", proc ["s", "s$b", "s$e", "acc", "acc$b", "acc$e"] ["i", "j", "c", "a", "$a", "$v"] scan_setBody) : PName × Proc),
    (("is_literal", proc ["p", "p$b", "p$e", "l"] ["at", "$a", "$v"] is_literalBody) : PName × Proc),
    (("search_core", proc ["s", "s$b", "s$e", "ls", "p", "p$b", "p$e", "lp", "init", "plain", "want_pos"] [("lit" : Var), ("c" : Var), ("pinned" : Var), ("go" : Var), ("s2" : Var), ("s2$b" : Var), ("s2$e" : Var), ("s1" : Var), ("s1$b" : Var), ("s1$e" : Var), ("st" : Var), ("st$b" : Var), ("st$e" : Var), ("res" : Var), ("res$b" : Var), ("res$e" : Var), ("was" : Var), ("was$b" : Var), ("was$e" : Var), ("se" : Var), ("se$b" : Var), ("se$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] search_coreBody) : PName × Proc),
    (("search_first", proc ["s", "s$b", "s$e", "ls", "p", "p$b", "p$e", "lp", "init", "plain"] ["$a", "$v"] search_firstBody) : PName × Proc),
    (("search_groups", proc ["s", "s$b", "s$e", "ls", "p", "p$b", "p$e", "lp", "init"] ["$a", "$v"] search_groupsBody) : PName × Proc),
    (("iter_start", proc ["s", "s$b", "s$e", "ls", "p", "p$b", "p$e", "lp", "init"] ["gm", "gm$b", "gm$e", "st", "st$b", "st$e", "t", "t$b", "t$e", "none", "none$b", "none$e", "$a", "$v"] iter_startBody) : PName × Proc),
    (("iter_step", proc ["gm", "gm$b", "gm$e"] [("st" : Var), ("st$b" : Var), ("st$e" : Var), ("none" : Var), ("none$b" : Var), ("none$e" : Var), ("src" : Var), ("src$b" : Var), ("src$e" : Var), ("se" : Var), ("se$b" : Var), ("se$e" : Var), ("pp" : Var), ("pp$b" : Var), ("pp$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("lm" : Var), ("lm$b" : Var), ("lm$e" : Var), ("$a" : Var), ("$v" : Var)] iter_stepBody) : PName × Proc),
    (("main", proc [] ["$a", "$v"] mainBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `16384` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 16384 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T922
