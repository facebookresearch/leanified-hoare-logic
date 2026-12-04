/-
  memsafe benchmark `memsafe_121`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T121Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T121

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

def rel_posBody : Cmd :=
  IF (V "pos" >=? 0) (
    G "ret_rel_pos" ::= V "pos" ;;
    RET) (
    IF (V "len" <? BV.sub 64 0 (BV.cast 64 (V "pos"))) (
      G "ret_rel_pos" ::= 0 ;;
      RET) (
      G "ret_rel_pos" ::= V "len" + V "pos" + 1 ;;
      RET))

def decode_seqBody : Cmd :=
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  "res" ::= 0 ;;
  IF (V "c" <? 128) (
    "res" ::= V "c") (
    IF (V "c" >=? 254) (
      (G "ret_decode_seq" ::= 0 ;;
       G "ret_decode_seq$b" ::= 0 ;;
       G "ret_decode_seq$e" ::= 0) ;;
      RET) (
      "count" ::= 0 ;;
      WHILE (BV.band 32 (V "c") 64 !=? 0) (
        "count" ::= V "count" + 1 ;;
        ("$a" ::= V "s" + V "count" ;;
         ASSERT (V "s$b" <=? V "s" + V "count" &&? V "s" + V "count" + 1 <=? V "s$e") ;;
         "cc" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (BV.band 32 (V "cc") 192 !=? 128) (
          (G "ret_decode_seq" ::= 0 ;;
           G "ret_decode_seq$b" ::= 0 ;;
           G "ret_decode_seq$e" ::= 0) ;;
          RET) ;;
        "res" ::= BV.bor 32 (BV.shl 32 (V "res") 6) (BV.band 32 (V "cc") 63) ;;
        "c" ::= BV.shl 32 (V "c") 1) ;;
      "res" ::= BV.bor 32 (V "res") (BV.shl 32 (BV.band 32 (V "c") 127) (V "count" * 5)) ;;
      IF (V "res" >? 2147483647) (
        (G "ret_decode_seq" ::= 0 ;;
         G "ret_decode_seq$b" ::= 0 ;;
         G "ret_decode_seq$e" ::= 0) ;;
        RET) (
        ("$a" ::= G "g_seq_min" + 4 * V "count" ;;
         ASSERT (G "g_seq_min$b" <=? G "g_seq_min" + 4 * V "count" &&? G "g_seq_min" + 4 * V "count" + 4 <=? G "g_seq_min$e") ;;
         "lim" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "res" <? V "lim") (
          (G "ret_decode_seq" ::= 0 ;;
           G "ret_decode_seq$b" ::= 0 ;;
           G "ret_decode_seq$e" ::= 0) ;;
          RET)) ;;
      "s" ::= V "s" + V "count" ;;
      "s$b" ::= V "s$b" ;;
      "s$e" ::= V "s$e")) ;;
  WHEN (V "exact" !=? 0) (
    WHEN (V "res" >? 1114111 ||? V "res" >=? 55296 &&? V "res" <=? 57343) (
      (G "ret_decode_seq" ::= 0 ;;
       G "ret_decode_seq$b" ::= 0 ;;
       G "ret_decode_seq$e" ::= 0) ;;
      RET)) ;;
  WHEN (V "val" !=? 0) (
    "$v" ::= V "res" ;;
    "$a" ::= V "val" + 0 ;;
    ASSERT (V "val$b" <=? V "val" + 0 &&? V "val" + 0 + 4 <=? V "val$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  G "ret_decode_seq" ::= V "s" + 1 ;;
  G "ret_decode_seq$b" ::= V "s$b" ;;
  G "ret_decode_seq$e" ::= V "s$e"

def list_codesBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "rel_pos" [V "i", V "len"] ;;
   "lo" ::= G "ret_rel_pos" ;;
   CALL "rel_pos" [V "j", V "len"] ;;
   "hi" ::= G "ret_rel_pos" ;;
   IF (V "loose" ==? 0) ("exact" ::= 1) ("exact" ::= 0) ;;
   WHEN (V "lo" <? 1) STOP ;;
   WHEN (V "len" <? V "hi") STOP ;;
   WHEN (V "hi" <? V "lo") (
     G "ret_list_codes" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "hi" - V "lo" >=? 2147483647) STOP ;;
   "n" ::= V "hi" - V "lo" + 1 ;;
   CALL "out_reserve" [V "n"] ;;
   "n" ::= 0 ;;
   ("se" ::= V "s" + V "hi" ;;
    "se$b" ::= V "s$b" ;;
    "se$e" ::= V "s$e") ;;
   ("s" ::= V "s" + (V "lo" - 1) ;;
    "s$b" ::= V "s$b" ;;
    "s$e" ::= V "s$e") ;;
   CALL "alloca" [4] ;;
   ("cell" ::= G "ret_alloca" + 0 ;;
    "cell$b" ::= G "ret_alloca$b" ;;
    "cell$e" ::= G "ret_alloca$e") ;;
   WHILE (V "s" <? V "se") (
     CALL "decode_seq" [V "s" + 0, V "s$b", V "s$e", V "cell" + 0, V "cell$b", V "cell$e", V "exact"] ;;
     ("s" ::= G "ret_decode_seq" + 0 ;;
      "s$b" ::= G "ret_decode_seq$b" ;;
      "s$e" ::= G "ret_decode_seq$e") ;;
     WHEN (V "s" ==? 0) STOP ;;
     ("$a" ::= V "cell" + 0 ;;
      ASSERT (V "cell$b" <=? V "cell" + 0 &&? V "cell" + 0 + 4 <=? V "cell$e") ;;
      "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     CALL "out_int" [V "code"] ;;
     "n" ::= V "n" + 1) ;;
   G "ret_list_codes" ::= V "n" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def mainBody : Cmd :=
  (G "$in" ::= 1 ;;
   G "$in$b" ::= 1 ;;
   G "$in$e" ::= 1 + G "$n" ;;
   G "heap_top" ::= (1 + G "$n" + 16) / 16 * 16 ;;
   G "stk_top" ::= G "mem_cap") ;;
  (CALL "galloc" [24] ;;
   (G "g_seq_min" ::= G "ret_galloc" + 0 ;;
    G "g_seq_min$b" ::= G "ret_galloc$b" ;;
    G "g_seq_min$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 4294967295 ;;
    "$a" ::= G "g_seq_min" + 0 ;;
    ASSERT (G "g_seq_min$b" <=? G "g_seq_min" + 0 &&? G "g_seq_min" + 0 + 4 <=? G "g_seq_min$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 128 ;;
    "$a" ::= G "g_seq_min" + 4 ;;
    ASSERT (G "g_seq_min$b" <=? G "g_seq_min" + 4 &&? G "g_seq_min" + 4 + 4 <=? G "g_seq_min$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2048 ;;
    "$a" ::= G "g_seq_min" + 8 ;;
    ASSERT (G "g_seq_min$b" <=? G "g_seq_min" + 8 &&? G "g_seq_min" + 8 + 4 <=? G "g_seq_min$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 65536 ;;
    "$a" ::= G "g_seq_min" + 12 ;;
    ASSERT (G "g_seq_min$b" <=? G "g_seq_min" + 12 &&? G "g_seq_min" + 12 + 4 <=? G "g_seq_min$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2097152 ;;
    "$a" ::= G "g_seq_min" + 16 ;;
    ASSERT (G "g_seq_min$b" <=? G "g_seq_min" + 16 &&? G "g_seq_min" + 16 + 4 <=? G "g_seq_min$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 67108864 ;;
    "$a" ::= G "g_seq_min" + 20 ;;
    ASSERT (G "g_seq_min$b" <=? G "g_seq_min" + 20 &&? G "g_seq_min" + 20 + 4 <=? G "g_seq_min$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   SKIP) ;;
  IF (G "$n" >? 0) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_i" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (G "h_i" >=? 128) (G "h_i" ::= G "h_i" - 256)) (
    G "h_i" ::= 1) ;;
  IF (G "$n" >? 1) (
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     G "h_j" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (G "h_j" >=? 128) (G "h_j" ::= G "h_j" - 256)) (
    G "h_j" ::= (Expr.lit (-1))) ;;
  IF (G "$n" >? 2) (
    ("$a" ::= G "$in" + 2 ;;
     ASSERT (G "$in$b" <=? G "$in" + 2 &&? G "$in" + 2 + 1 <=? G "$in$e") ;;
     G "h_x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (G "h_x" >=? 128) (G "h_x" ::= G "h_x" - 256)) (
    G "h_x" ::= 0) ;;
  IF (G "$n" >? 3) (
    G "h_off" ::= 3 ;;
    G "h_avail" ::= G "$n" - 3) (
    G "h_off" ::= G "$n" ;;
    G "h_avail" ::= 0) ;;
  G "h_ls" ::= G "h_avail" ;;
  (CALL "malloc" [24 * (G "h_ls" + 2)] ;;
   (G "o_tab" ::= G "ret_malloc" + 0 ;;
    G "o_tab$b" ::= G "ret_malloc$b" ;;
    G "o_tab$e" ::= G "ret_malloc$e") ;;
   WHEN (G "o_tab" ==? 0) STOP ;;
   G "o_cap" ::= G "h_ls" + 2 ;;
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
  CALL "list_codes" [G "h_s" + 0, G "h_s$b", G "h_s$e", G "h_ls", G "h_i", G "h_j", G "h_x"] ;;
  G "h_count" ::= G "ret_list_codes"

/-- Listing the code points of the multi-byte character sequences that start in
a range of a string, with the decoder of the library code. The harness
reads three leading input bytes, signed: the first and last positions of the
range (1 and -1 if the input is shorter) and the loose-mode flag (nonzero for
loose, off if the input is shorter); the rest of the input is the string,
copied into an exact-size NUL-terminated heap string. The output table has
room for one value per byte of the string, and two more. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("o_tab" : GVar), ("o_tab$b" : GVar), ("o_tab$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("ret_seek_bytes" : GVar), ("ret_seek_bytes$b" : GVar), ("ret_seek_bytes$e" : GVar), ("o_cap" : GVar), ("o_used" : GVar), ("h_off" : GVar), ("h_avail" : GVar), ("h_k" : GVar), ("h_ls" : GVar), ("h_lp" : GVar), ("h_i" : GVar), ("h_j" : GVar), ("h_x" : GVar), ("h_count" : GVar), ("ret_abs_start" : GVar), ("ret_rel_pos" : GVar), ("ret_count_chars" : GVar), ("ret_list_codes" : GVar), ("g_seq_min" : GVar), ("g_seq_min$b" : GVar), ("g_seq_min$e" : GVar), ("ret_decode_seq" : GVar), ("ret_decode_seq$b" : GVar), ("ret_decode_seq$e" : GVar)]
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
    (("rel_pos", proc ["pos", "len"] ["$a", "$v"] rel_posBody) : PName × Proc),
    (("decode_seq", proc ["s", "s$b", "s$e", "val", "val$b", "val$e", "exact"] ["c", "res", "count", "cc", "lim", "$a", "$v"] decode_seqBody) : PName × Proc),
    (("list_codes", proc ["s", "s$b", "s$e", "len", "i", "j", "loose"] ["lo", "hi", "n", "exact", "code", "se", "se$b", "se$e", "cell", "cell$b", "cell$e", "$a", "$v", "$sp"] list_codesBody) : PName × Proc),
    (("main", proc [] ["$a", "$v"] mainBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T121
