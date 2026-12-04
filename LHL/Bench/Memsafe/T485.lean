/-
  memsafe benchmark `memsafe_485`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T485Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T485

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
  CALL "galloc" [12] ;;
  (G "g_pre" ::= G "ret_galloc" + 0 ;;
   G "g_pre$b" ::= G "ret_galloc$b" ;;
   G "g_pre$e" ::= G "ret_galloc$e") ;;
  ("$v" ::= 255 ;;
   "$a" ::= G "g_pre" + 10 ;;
   ASSERT (G "g_pre$b" <=? G "g_pre" + 10 &&? G "g_pre" + 10 + 1 <=? G "g_pre$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 255 ;;
   "$a" ::= G "g_pre" + 11 ;;
   ASSERT (G "g_pre$b" <=? G "g_pre" + 11 &&? G "g_pre" + 11 + 1 <=? G "g_pre$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  IF (G "$n" <? 17) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_cap" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "malloc" [G "h_cap"] ;;
    (G "h_out" ::= G "ret_malloc" + 0 ;;
     G "h_out$b" ::= G "ret_malloc$b" ;;
     G "h_out$e" ::= G "ret_malloc$e") ;;
    CALL "net_to_text" [G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_cap", G "$in" + 1, G "$in$b", G "$in$e"] ;;
    G "h_r" ::= G "ret_net_to_text" + 0 ;;
    G "h_r$b" ::= G "ret_net_to_text$b" ;;
    G "h_r$e" ::= G "ret_net_to_text$e")

def write_numBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("tmp" ::= G "ret_alloca" + 0 ;;
    "tmp$b" ::= G "ret_alloca$b" ;;
    "tmp$e" ::= G "ret_alloca$e") ;;
   "k" ::= 0 ;;
   ("d" ::= BV.urem 32 (V "val") (BV.cast 32 (V "radix")) ;;
    IF (V "d" <? 10) (
      "$v" ::= BV.add 32 48 (V "d") ;;
      "$a" ::= V "tmp" + V "k" ;;
      ASSERT (V "tmp$b" <=? V "tmp" + V "k" &&? V "tmp" + V "k" + 1 <=? V "tmp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) (
      "$v" ::= BV.sub 32 (BV.add 32 97 (V "d")) 10 ;;
      "$a" ::= V "tmp" + V "k" ;;
      ASSERT (V "tmp$b" <=? V "tmp" + V "k" &&? V "tmp" + V "k" + 1 <=? V "tmp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
    "k" ::= V "k" + 1 ;;
    "val" ::= BV.udiv 32 (V "val") (BV.cast 32 (V "radix"))) ;;
   WHILE (V "val" !=? 0) (
     "d" ::= BV.urem 32 (V "val") (BV.cast 32 (V "radix")) ;;
     IF (V "d" <? 10) (
       "$v" ::= BV.add 32 48 (V "d") ;;
       "$a" ::= V "tmp" + V "k" ;;
       ASSERT (V "tmp$b" <=? V "tmp" + V "k" &&? V "tmp" + V "k" + 1 <=? V "tmp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) (
       "$v" ::= BV.sub 32 (BV.add 32 97 (V "d")) 10 ;;
       "$a" ::= V "tmp" + V "k" ;;
       ASSERT (V "tmp$b" <=? V "tmp" + V "k" &&? V "tmp" + V "k" + 1 <=? V "tmp$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
     "k" ::= V "k" + 1 ;;
     "val" ::= BV.udiv 32 (V "val") (BV.cast 32 (V "radix"))) ;;
   WHILE (V "k" >? 0) (
     "k" ::= V "k" - 1 ;;
     ("$a" ::= V "tmp" + V "k" ;;
      ASSERT (V "tmp$b" <=? V "tmp" + V "k" &&? V "tmp" + V "k" + 1 <=? V "tmp$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "pp" + 0 ;;
      ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
      "q" ::= A "mem" (V "$a") ;;
      "q$b" ::= A "mbase" (V "$a") ;;
      "q$e" ::= A "mend" (V "$a")) ;;
     ("q1" ::= V "q" + 1 ;;
      "q1$b" ::= V "q$b" ;;
      "q1$e" ::= V "q$e") ;;
     ("$v" ::= V "q1" ;;
      "$a" ::= V "pp" + 0 ;;
      ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
      "mbase"⟦V "$a"⟧ ::= V "q1$b" ;;
      "mend"⟦V "$a"⟧ ::= V "q1$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     "$v" ::= V "x" ;;
     "$a" ::= V "q" + 0 ;;
     ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
   "k" ::= V "k" - 1) ;;
  G "stk_top" ::= V "$sp"

def net_to_textBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [46] ;;
   ("tmp" ::= G "ret_alloca" + 0 ;;
    "tmp$b" ::= G "ret_alloca$b" ;;
    "tmp$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [8] ;;
   ("pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "tmp" ;;
    "$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "tmp$b" ;;
    "mend"⟦V "$a"⟧ ::= V "tmp$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   "top_at" ::= -1 ;;
   "top_n" ::= 0 ;;
   "run_at" ::= -1 ;;
   "run_n" ::= 0 ;;
   WHEN (V "cap" <=? 2) (
     (G "ret_net_to_text" ::= 0 ;;
      G "ret_net_to_text$b" ::= 0 ;;
      G "ret_net_to_text$e" ::= 0) ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "memcmp" [V "na" + 0, V "na$b", V "na$e", G "g_pre" + 0, G "g_pre$b", G "g_pre$e", 12] ;;
   WHEN (G "ret_memcmp" ==? 0) (
     "i" ::= 0 ;;
     WHILE (V "i" <? 4) (
       WHEN (V "i" !=? 0) (
         ("$a" ::= V "pp" + 0 ;;
          ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
          "q" ::= A "mem" (V "$a") ;;
          "q$b" ::= A "mbase" (V "$a") ;;
          "q$e" ::= A "mend" (V "$a")) ;;
         ("q1" ::= V "q" + 1 ;;
          "q1$b" ::= V "q$b" ;;
          "q1$e" ::= V "q$e") ;;
         ("$v" ::= V "q1" ;;
          "$a" ::= V "pp" + 0 ;;
          ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "q1$b" ;;
          "mend"⟦V "$a"⟧ ::= V "q1$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         "$v" ::= 46 ;;
         "$a" ::= V "q" + 0 ;;
         ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       ("$a" ::= V "na" + (12 + V "i") ;;
        ASSERT (V "na$b" <=? V "na" + (12 + V "i") &&? V "na" + (12 + V "i") + 1 <=? V "na$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       CALL "write_num" [V "pp" + 0, V "pp$b", V "pp$e", V "x", 10] ;;
       "i" ::= V "i" + 1) ;;
     ("$a" ::= V "pp" + 0 ;;
      ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
      "q" ::= A "mem" (V "$a") ;;
      "q$b" ::= A "mbase" (V "$a") ;;
      "q$e" ::= A "mend" (V "$a")) ;;
     "len" ::= V "q" - V "tmp" ;;
     WHEN (V "cap" <=? V "len") (
       (G "ret_net_to_text" ::= 0 ;;
        G "ret_net_to_text$b" ::= 0 ;;
        G "ret_net_to_text$e" ::= 0) ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     CALL "memcpy" [V "out" + 0, V "out$b", V "out$e", V "tmp" + 0, V "tmp$b", V "tmp$e", V "len"] ;;
     ("$v" ::= 0 ;;
      "$a" ::= V "out" + V "len" ;;
      ASSERT (V "out$b" <=? V "out" + V "len" &&? V "out" + V "len" + 1 <=? V "out$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     (G "ret_net_to_text" ::= V "out" + 0 ;;
      G "ret_net_to_text$b" ::= V "out$b" ;;
      G "ret_net_to_text$e" ::= V "out$e") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 8) (
     (("$a" ::= V "na" + V "i" * 2 ;;
       ASSERT (V "na$b" <=? V "na" + V "i" * 2 &&? V "na" + V "i" * 2 + 1 <=? V "na$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      ("$a" ::= V "na" + (V "i" * 2 + 1) ;;
       ASSERT (V "na$b" <=? V "na" + (V "i" * 2 + 1) &&? V "na" + (V "i" * 2 + 1) + 1 <=? V "na$e") ;;
       "y" ::= A "mem" (V "$a") + 256 * 0) ;;
      "word" ::= BV.bor 32 (BV.shl 32 (V "x") 8) (V "y")) ;;
     IF (V "word" ==? 0) (
       WHEN (V "run_at" <? 0) ("run_at" ::= V "i") ;;
       "run_n" ::= V "run_n" + 1) (
       WHEN (V "top_n" <? V "run_n") (
         "top_at" ::= V "run_at" ;;
         "top_n" ::= V "run_n") ;;
       "run_at" ::= -1 ;;
       "run_n" ::= 0) ;;
     "i" ::= V "i" + 1) ;;
   WHEN (V "top_n" <? V "run_n") (
     "top_at" ::= V "run_at" ;;
     "top_n" ::= V "run_n") ;;
   WHEN (V "top_n" <? 2) ("top_at" ::= -1) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 8) (
     IF (V "i" ==? V "top_at") (
       (("$a" ::= V "pp" + 0 ;;
         ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
         "q" ::= A "mem" (V "$a") ;;
         "q$b" ::= A "mbase" (V "$a") ;;
         "q$e" ::= A "mend" (V "$a")) ;;
        ("q1" ::= V "q" + 1 ;;
         "q1$b" ::= V "q$b" ;;
         "q1$e" ::= V "q$e") ;;
        ("$v" ::= V "q1" ;;
         "$a" ::= V "pp" + 0 ;;
         ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "q1$b" ;;
         "mend"⟦V "$a"⟧ ::= V "q1$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        "$v" ::= 58 ;;
        "$a" ::= V "q" + 0 ;;
        ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       (("$a" ::= V "pp" + 0 ;;
         ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
         "q" ::= A "mem" (V "$a") ;;
         "q$b" ::= A "mbase" (V "$a") ;;
         "q$e" ::= A "mend" (V "$a")) ;;
        ("q1" ::= V "q" + 1 ;;
         "q1$b" ::= V "q$b" ;;
         "q1$e" ::= V "q$e") ;;
        ("$v" ::= V "q1" ;;
         "$a" ::= V "pp" + 0 ;;
         ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
         "mbase"⟦V "$a"⟧ ::= V "q1$b" ;;
         "mend"⟦V "$a"⟧ ::= V "q1$e" ;;
         "mem"⟦V "$a"⟧ ::= V "$v" ;;
         "mem"⟦V "$a" + 1⟧ ::= 0 ;;
         "mem"⟦V "$a" + 2⟧ ::= 0 ;;
         "mem"⟦V "$a" + 3⟧ ::= 0 ;;
         "mem"⟦V "$a" + 4⟧ ::= 0 ;;
         "mem"⟦V "$a" + 5⟧ ::= 0 ;;
         "mem"⟦V "$a" + 6⟧ ::= 0 ;;
         "mem"⟦V "$a" + 7⟧ ::= 0 ;;
         SKIP) ;;
        "$v" ::= 58 ;;
        "$a" ::= V "q" + 0 ;;
        ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) ;;
       "i" ::= V "i" + V "top_n" - 1) (
       WHEN (V "i" !=? 0 &&? (V "top_at" <? 0 ||? V "i" !=? V "top_at" + V "top_n")) (
         ("$a" ::= V "pp" + 0 ;;
          ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
          "q" ::= A "mem" (V "$a") ;;
          "q$b" ::= A "mbase" (V "$a") ;;
          "q$e" ::= A "mend" (V "$a")) ;;
         ("q1" ::= V "q" + 1 ;;
          "q1$b" ::= V "q$b" ;;
          "q1$e" ::= V "q$e") ;;
         ("$v" ::= V "q1" ;;
          "$a" ::= V "pp" + 0 ;;
          ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
          "mbase"⟦V "$a"⟧ ::= V "q1$b" ;;
          "mend"⟦V "$a"⟧ ::= V "q1$e" ;;
          "mem"⟦V "$a"⟧ ::= V "$v" ;;
          "mem"⟦V "$a" + 1⟧ ::= 0 ;;
          "mem"⟦V "$a" + 2⟧ ::= 0 ;;
          "mem"⟦V "$a" + 3⟧ ::= 0 ;;
          "mem"⟦V "$a" + 4⟧ ::= 0 ;;
          "mem"⟦V "$a" + 5⟧ ::= 0 ;;
          "mem"⟦V "$a" + 6⟧ ::= 0 ;;
          "mem"⟦V "$a" + 7⟧ ::= 0 ;;
          SKIP) ;;
         "$v" ::= 58 ;;
         "$a" ::= V "q" + 0 ;;
         ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       (("$a" ::= V "na" + V "i" * 2 ;;
         ASSERT (V "na$b" <=? V "na" + V "i" * 2 &&? V "na" + V "i" * 2 + 1 <=? V "na$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$a" ::= V "na" + (V "i" * 2 + 1) ;;
         ASSERT (V "na$b" <=? V "na" + (V "i" * 2 + 1) &&? V "na" + (V "i" * 2 + 1) + 1 <=? V "na$e") ;;
         "y" ::= A "mem" (V "$a") + 256 * 0) ;;
        "word" ::= BV.bor 32 (BV.shl 32 (V "x") 8) (V "y")) ;;
       CALL "write_num" [V "pp" + 0, V "pp$b", V "pp$e", V "word", 16]) ;;
     "i" ::= V "i" + 1) ;;
   ("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
    "q" ::= A "mem" (V "$a") ;;
    "q$b" ::= A "mbase" (V "$a") ;;
    "q$e" ::= A "mend" (V "$a")) ;;
   "len" ::= V "q" - V "tmp" ;;
   WHEN (V "cap" <=? V "len") (
     (G "ret_net_to_text" ::= 0 ;;
      G "ret_net_to_text$b" ::= 0 ;;
      G "ret_net_to_text$e" ::= 0) ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "memcpy" [V "out" + 0, V "out$b", V "out$e", V "tmp" + 0, V "tmp$b", V "tmp$e", V "len"] ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "out" + V "len" ;;
    ASSERT (V "out$b" <=? V "out" + V "len" &&? V "out" + V "len" + 1 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   (G "ret_net_to_text" ::= V "out" + 0 ;;
    G "ret_net_to_text$b" ::= V "out$b" ;;
    G "ret_net_to_text$e" ::= V "out$e") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- A 16-byte network address to text: four dotted decimal numbers when the
first 12 bytes are ten zeros and two `0xFF` (a constant prefix, a static
object), otherwise eight colon-separated base-16 groups with the longest run
of at least two zero groups written `::`. The text is built in a 46-byte stack
buffer, then copied with its NUL to the output when it fits. The first input
byte is the output size; the next 16 are the address (shorter inputs stop). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_net_to_text" : GVar), ("ret_net_to_text$b" : GVar), ("ret_net_to_text$e" : GVar), ("g_pre" : GVar), ("g_pre$b" : GVar), ("g_pre$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_r" : GVar), ("h_r$b" : GVar), ("h_r$e" : GVar), ("h_short" : GVar), ("h_cap" : GVar)]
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
    ("write_num", proc ["pp", "pp$b", "pp$e", "val", "radix"] ["k", "d", "x", "tmp", "tmp$b", "tmp$e", "q", "q$b", "q$e", "q1", "q1$b", "q1$e", "$a", "$v", "$sp"] write_numBody),
    ("net_to_text", proc ["out", "out$b", "out$e", "cap", "na", "na$b", "na$e"] [("i" : Var), ("top_at" : Var), ("top_n" : Var), ("run_at" : Var), ("run_n" : Var), ("len" : Var), ("x" : Var), ("y" : Var), ("word" : Var), ("tmp" : Var), ("tmp$b" : Var), ("tmp$e" : Var), ("pp" : Var), ("pp$b" : Var), ("pp$e" : Var), ("q" : Var), ("q$b" : Var), ("q$e" : Var), ("q1" : Var), ("q1$b" : Var), ("q1$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] net_to_textBody)]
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

end LHL.Bench.Memsafe.T485
