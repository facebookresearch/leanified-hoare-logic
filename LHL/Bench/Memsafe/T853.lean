/-
  memsafe benchmark `memsafe_853`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T853Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T853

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
  (CALL "galloc" [32] ;;
   (G "g_dalc" ::= G "ret_galloc" + 0 ;;
    G "g_dalc$b" ::= G "ret_galloc$b" ;;
    G "g_dalc$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_dalc" + 0 ;;
    ASSERT (G "g_dalc$b" <=? G "g_dalc" + 0 &&? G "g_dalc" + 0 + 8 <=? G "g_dalc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= G "g_dalc" + 8 ;;
    ASSERT (G "g_dalc$b" <=? G "g_dalc" + 8 &&? G "g_dalc" + 8 + 8 <=? G "g_dalc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_dalc" + 16 ;;
    ASSERT (G "g_dalc$b" <=? G "g_dalc" + 16 &&? G "g_dalc" + 16 + 8 <=? G "g_dalc$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   (G "h_t" ::= 0 ;;
    G "h_t$b" ::= 0 ;;
    G "h_t$e" ::= 0) ;;
   "$v" ::= G "h_t" ;;
   "$a" ::= G "g_dalc" + 24 ;;
   ASSERT (G "g_dalc$b" <=? G "g_dalc" + 24 &&? G "g_dalc" + 24 + 8 <=? G "g_dalc$e") ;;
   "mbase"⟦V "$a"⟧ ::= G "h_t$b" ;;
   "mend"⟦V "$a"⟧ ::= G "h_t$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  (G "h_t" ::= 0 ;;
   G "h_t$b" ::= 0 ;;
   G "h_t$e" ::= 0) ;;
  CALL "tree_make" [G "h_t" + 0, G "h_t$b", G "h_t$e"] ;;
  (G "h_doc" ::= G "ret_tree_make" + 0 ;;
   G "h_doc$b" ::= G "ret_tree_make$b" ;;
   G "h_doc$e" ::= G "ret_tree_make$e") ;;
  IF (G "h_doc" ==? 0) (
    G "h_kind" ::= 0) (
    G "h_kind" ::= 1 ;;
    G "h_h" ::= 0 ;;
    G "h_count" ::= 0 ;;
    G "h_links" ::= 0 ;;
    G "h_i" ::= 0 ;;
    WHILE (G "h_i" <=? G "$n") (
      G "h_j" ::= G "h_i" ;;
      G "h_go" ::= 1 ;;
      WHILE (G "h_go" ==? 1 &&? G "h_j" <? G "$n") (
        ("$a" ::= G "$in" + G "h_j" ;;
         ASSERT (G "$in$b" <=? G "$in" + G "h_j" &&? G "$in" + G "h_j" + 1 <=? G "$in$e") ;;
         G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (G "h_c" !=? 0) (G "h_j" ::= G "h_j" + 1) (G "h_go" ::= 0)) ;;
      CALL "tree_text" [G "h_doc" + 0, G "h_doc$b", G "h_doc$e", G "$in" + G "h_i", G "$in$b", G "$in$e", G "h_j" - G "h_i"] ;;
      (G "h_v" ::= G "ret_tree_text" + 0 ;;
       G "h_v$b" ::= G "ret_tree_text$b" ;;
       G "h_v$e" ::= G "ret_tree_text$e") ;;
      IF (G "h_v" ==? 0) (
        G "h_h" ::= BV.add 32 (BV.mul 32 (G "h_h") 31) 65535) (
        ("$a" ::= G "h_v" + 8 ;;
         ASSERT (G "h_v$b" <=? G "h_v" + 8 &&? G "h_v" + 8 + 8 <=? G "h_v$e") ;;
         G "h_s" ::= A "mem" (V "$a") ;;
         G "h_s$b" ::= A "mbase" (V "$a") ;;
         G "h_s$e" ::= A "mend" (V "$a")) ;;
        G "h_k" ::= 0 ;;
        WHILE (G "h_k" <=? G "h_j" - G "h_i") (
          ("$a" ::= G "h_s" + G "h_k" ;;
           ASSERT (G "h_s$b" <=? G "h_s" + G "h_k" &&? G "h_s" + G "h_k" + 1 <=? G "h_s$e") ;;
           G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
          G "h_h" ::= BV.add 32 (BV.mul 32 (G "h_h") 31) (G "h_c") ;;
          G "h_k" ::= G "h_k" + 1)) ;;
      G "h_count" ::= BV.add 32 (G "h_count") 1 ;;
      G "h_i" ::= G "h_j" + 1) ;;
    ("$a" ::= G "h_doc" + (40 + 32) ;;
     ASSERT (G "h_doc$b" <=? G "h_doc" + (40 + 32) &&? G "h_doc" + (40 + 32) + 8 <=? G "h_doc$e") ;;
     G "h_p" ::= A "mem" (V "$a") ;;
     G "h_p$b" ::= A "mbase" (V "$a") ;;
     G "h_p$e" ::= A "mend" (V "$a")) ;;
    WHILE (G "h_p" !=? 0) (
      G "h_links" ::= BV.add 32 (G "h_links") 1 ;;
      "$a" ::= G "h_p" + 0 ;;
      ASSERT (G "h_p$b" <=? G "h_p" + 0 &&? G "h_p" + 0 + 8 <=? G "h_p$e") ;;
      G "h_p" ::= A "mem" (V "$a") ;;
      G "h_p$b" ::= A "mbase" (V "$a") ;;
      G "h_p$e" ::= A "mend" (V "$a")))

def tree_makeBody : Cmd :=
  WHEN (V "alcp" ==? 0) (
    "alcp" ::= G "g_dalc" + 0 ;;
    "alcp$b" ::= G "g_dalc$b" ;;
    "alcp$e" ::= G "g_dalc$e") ;;
  (("$a" ::= V "alcp" + 0 ;;
    ASSERT (V "alcp$b" <=? V "alcp" + 0 &&? V "alcp" + 0 + 8 <=? V "alcp$e") ;;
    "fn" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "alcp" + 24 ;;
    ASSERT (V "alcp$b" <=? V "alcp" + 24 &&? V "alcp" + 24 + 8 <=? V "alcp$e") ;;
    "cx" ::= A "mem" (V "$a") ;;
    "cx$b" ::= A "mbase" (V "$a") ;;
    "cx$e" ::= A "mend" (V "$a")) ;;
   IF (V "fn" ==? 1) (
     CALL "malloc" [120] ;;
     "doc" ::= G "ret_malloc" + 0 ;;
     "doc$b" ::= G "ret_malloc$b" ;;
     "doc$e" ::= G "ret_malloc$e") (
     FAIL)) ;;
  WHEN (V "doc" ==? 0) (
    ("t" ::= 0 ;;
     "t$b" ::= 0 ;;
     "t$e" ::= 0) ;;
    (G "ret_tree_make" ::= V "t" + 0 ;;
     G "ret_tree_make$b" ::= V "t$b" ;;
     G "ret_tree_make$e" ::= V "t$e") ;;
    RET) ;;
  CALL "memset" [V "doc" + 0, V "doc$b", V "doc$e", 0, 120] ;;
  CALL "memcpy" [V "doc" + 8, V "doc$b", V "doc$e", V "alcp" + 0, V "alcp$b", V "alcp$e", 32] ;;
  ("$v" ::= 256 ;;
   "$a" ::= V "doc" + (40 + 16) ;;
   ASSERT (V "doc$b" <=? V "doc" + (40 + 16) &&? V "doc" + (40 + 16) + 8 <=? V "doc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 268435456 ;;
   "$a" ::= V "doc" + (40 + 24) ;;
   ASSERT (V "doc$b" <=? V "doc" + (40 + 24) &&? V "doc" + (40 + 24) + 8 <=? V "doc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 384 ;;
   "$a" ::= V "doc" + (80 + 16) ;;
   ASSERT (V "doc$b" <=? V "doc" + (80 + 16) &&? V "doc" + (80 + 16) + 8 <=? V "doc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= 402653184 ;;
   "$a" ::= V "doc" + (80 + 24) ;;
   ASSERT (V "doc$b" <=? V "doc" + (80 + 24) &&? V "doc" + (80 + 24) + 8 <=? V "doc$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_tree_make" ::= V "doc" + 0 ;;
   G "ret_tree_make$b" ::= V "doc$b" ;;
   G "ret_tree_make$e" ::= V "doc$e") ;;
  RET

def text_growBody : Cmd :=
  "size" ::= BV.add 64 (V "len") 8 ;;
  ("$a" ::= V "bin" + 16 ;;
   ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "size" <? V "x") (
    "$a" ::= V "bin" + 16 ;;
    ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
    "size" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  (("$a" ::= V "alc" + 0 ;;
    ASSERT (V "alc$b" <=? V "alc" + 0 &&? V "alc" + 0 + 8 <=? V "alc$e") ;;
    "fn" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "alc" + 24 ;;
    ASSERT (V "alc$b" <=? V "alc" + 24 &&? V "alc" + 24 + 8 <=? V "alc$e") ;;
    "cx" ::= A "mem" (V "$a") ;;
    "cx$b" ::= A "mbase" (V "$a") ;;
    "cx$e" ::= A "mend" (V "$a")) ;;
   IF (V "fn" ==? 1) (
     CALL "malloc" [V "size"] ;;
     "chunk" ::= G "ret_malloc" + 0 ;;
     "chunk$b" ::= G "ret_malloc$b" ;;
     "chunk$e" ::= G "ret_malloc$e") (
     FAIL)) ;;
  WHEN (V "chunk" ==? 0) (
    G "ret_text_grow" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "bin" + 32 ;;
   ASSERT (V "bin$b" <=? V "bin" + 32 &&? V "bin" + 32 + 8 <=? V "bin$e") ;;
   "t" ::= A "mem" (V "$a") ;;
   "t$b" ::= A "mbase" (V "$a") ;;
   "t$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "chunk" + 0 ;;
   ASSERT (V "chunk$b" <=? V "chunk" + 0 &&? V "chunk" + 0 + 8 <=? V "chunk$e") ;;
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
  ("$v" ::= V "chunk" ;;
   "$a" ::= V "bin" + 32 ;;
   ASSERT (V "bin$b" <=? V "bin" + 32 &&? V "bin" + 32 + 8 <=? V "bin$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "chunk$b" ;;
   "mend"⟦V "$a"⟧ ::= V "chunk$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("t" ::= V "chunk" + 8 ;;
   "t$b" ::= V "chunk$b" ;;
   "t$e" ::= V "chunk$e") ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "bin" + 0 ;;
   ASSERT (V "bin$b" <=? V "bin" + 0 &&? V "bin" + 0 + 8 <=? V "bin$e") ;;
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
  ("t" ::= V "chunk" + V "size" ;;
   "t$b" ::= V "chunk$b" ;;
   "t$e" ::= V "chunk$e") ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "bin" + 8 ;;
   ASSERT (V "bin$b" <=? V "bin" + 8 &&? V "bin" + 8 + 8 <=? V "bin$e") ;;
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
  ("$a" ::= V "bin" + 16 ;;
   ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "bin" + 24 ;;
   ASSERT (V "bin$b" <=? V "bin" + 24 &&? V "bin" + 24 + 8 <=? V "bin$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  IF (BV.mul 64 (V "x") 2 <? V "y") (
    ("$a" ::= V "bin" + 16 ;;
     ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "size" ::= BV.mul 64 (V "x") 2) (
    "$a" ::= V "bin" + 24 ;;
    ASSERT (V "bin$b" <=? V "bin" + 24 &&? V "bin" + 24 + 8 <=? V "bin$e") ;;
    "size" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= V "size" ;;
   "$a" ::= V "bin" + 16 ;;
   ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_text_grow" ::= 1 ;;
  RET

def slot_growBody : Cmd :=
  WHEN (BV.sub 64 (BV.udiv 64 18446744073709551615 24) 16 <=? V "count") (
    G "ret_slot_grow" ::= 0 ;;
    RET) ;;
  "size" ::= BV.mul 64 (BV.add 64 (V "count") 1) 24 ;;
  ("$a" ::= V "bin" + 16 ;;
   ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "size" <? V "x") (
    "$a" ::= V "bin" + 16 ;;
    ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
    "size" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  (("$a" ::= V "alc" + 0 ;;
    ASSERT (V "alc$b" <=? V "alc" + 0 &&? V "alc" + 0 + 8 <=? V "alc$e") ;;
    "fn" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "alc" + 24 ;;
    ASSERT (V "alc$b" <=? V "alc" + 24 &&? V "alc" + 24 + 8 <=? V "alc$e") ;;
    "cx" ::= A "mem" (V "$a") ;;
    "cx$b" ::= A "mbase" (V "$a") ;;
    "cx$e" ::= A "mend" (V "$a")) ;;
   IF (V "fn" ==? 1) (
     CALL "malloc" [V "size"] ;;
     "chunk" ::= G "ret_malloc" + 0 ;;
     "chunk$b" ::= G "ret_malloc$b" ;;
     "chunk$e" ::= G "ret_malloc$e") (
     FAIL)) ;;
  WHEN (V "chunk" ==? 0) (
    G "ret_slot_grow" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "bin" + 32 ;;
   ASSERT (V "bin$b" <=? V "bin" + 32 &&? V "bin" + 32 + 8 <=? V "bin$e") ;;
   "t" ::= A "mem" (V "$a") ;;
   "t$b" ::= A "mbase" (V "$a") ;;
   "t$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "chunk" + 0 ;;
   ASSERT (V "chunk$b" <=? V "chunk" + 0 &&? V "chunk" + 0 + 8 <=? V "chunk$e") ;;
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
  ("$v" ::= V "chunk" ;;
   "$a" ::= V "bin" + 32 ;;
   ASSERT (V "bin$b" <=? V "bin" + 32 &&? V "bin" + 32 + 8 <=? V "bin$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "chunk$b" ;;
   "mend"⟦V "$a"⟧ ::= V "chunk$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("t" ::= V "chunk" + 24 ;;
   "t$b" ::= V "chunk$b" ;;
   "t$e" ::= V "chunk$e") ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "bin" + 0 ;;
   ASSERT (V "bin$b" <=? V "bin" + 0 &&? V "bin" + 0 + 8 <=? V "bin$e") ;;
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
  ("t" ::= V "chunk" + V "size" ;;
   "t$b" ::= V "chunk$b" ;;
   "t$e" ::= V "chunk$e") ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "bin" + 8 ;;
   ASSERT (V "bin$b" <=? V "bin" + 8 &&? V "bin" + 8 + 8 <=? V "bin$e") ;;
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
  ("$a" ::= V "bin" + 16 ;;
   ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "bin" + 24 ;;
   ASSERT (V "bin$b" <=? V "bin" + 24 &&? V "bin" + 24 + 8 <=? V "bin$e") ;;
   "y" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  IF (BV.mul 64 (V "x") 2 <? V "y") (
    ("$a" ::= V "bin" + 16 ;;
     ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "size" ::= BV.mul 64 (V "x") 2) (
    "$a" ::= V "bin" + 24 ;;
    ASSERT (V "bin$b" <=? V "bin" + 24 &&? V "bin" + 24 + 8 <=? V "bin$e") ;;
    "size" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= V "size" ;;
   "$a" ::= V "bin" + 16 ;;
   ASSERT (V "bin$b" <=? V "bin" + 16 &&? V "bin" + 16 + 8 <=? V "bin$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_slot_grow" ::= 1 ;;
  RET

def tree_slotsBody : Cmd :=
  ("alc" ::= V "doc" + 8 ;;
   "alc$b" ::= V "doc$b" ;;
   "alc$e" ::= V "doc$e") ;;
  ("bin" ::= V "doc" + 80 ;;
   "bin$b" ::= V "doc$b" ;;
   "bin$e" ::= V "doc$e") ;;
  ("$a" ::= V "bin" + 8 ;;
   ASSERT (V "bin$b" <=? V "bin" + 8 &&? V "bin" + 8 + 8 <=? V "bin$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "bin" + 0 ;;
   ASSERT (V "bin$b" <=? V "bin" + 0 &&? V "bin" + 0 + 8 <=? V "bin$e") ;;
   "b" ::= A "mem" (V "$a") ;;
   "b$b" ::= A "mbase" (V "$a") ;;
   "b$e" ::= A "mend" (V "$a")) ;;
  WHEN ((V "a" - V "b") / 24 <? V "count") (
    CALL "slot_grow" [V "bin" + 0, V "bin$b", V "bin$e", V "alc" + 0, V "alc$b", V "alc$e", V "count"] ;;
    WHEN (G "ret_slot_grow" ==? 0) (
      ("t" ::= 0 ;;
       "t$b" ::= 0 ;;
       "t$e" ::= 0) ;;
      (G "ret_tree_slots" ::= V "t" + 0 ;;
       G "ret_tree_slots$b" ::= V "t$b" ;;
       G "ret_tree_slots$e" ::= V "t$e") ;;
      RET)) ;;
  ("$a" ::= V "bin" + 0 ;;
   ASSERT (V "bin$b" <=? V "bin" + 0 &&? V "bin" + 0 + 8 <=? V "bin$e") ;;
   "v" ::= A "mem" (V "$a") ;;
   "v$b" ::= A "mbase" (V "$a") ;;
   "v$e" ::= A "mend" (V "$a")) ;;
  ("t" ::= V "v" + 24 * V "count" ;;
   "t$b" ::= V "v$b" ;;
   "t$e" ::= V "v$e") ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "bin" + 0 ;;
   ASSERT (V "bin$b" <=? V "bin" + 0 &&? V "bin" + 0 + 8 <=? V "bin$e") ;;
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
  (G "ret_tree_slots" ::= V "v" + 0 ;;
   G "ret_tree_slots$b" ::= V "v$b" ;;
   G "ret_tree_slots$e" ::= V "v$e") ;;
  RET

def tree_copyBody : Cmd :=
  ("alc" ::= V "doc" + 8 ;;
   "alc$b" ::= V "doc$b" ;;
   "alc$e" ::= V "doc$e") ;;
  ("bin" ::= V "doc" + 40 ;;
   "bin$b" ::= V "doc$b" ;;
   "bin$e" ::= V "doc$e") ;;
  WHEN (V "str" ==? 0) (
    ("t" ::= 0 ;;
     "t$b" ::= 0 ;;
     "t$e" ::= 0) ;;
    (G "ret_tree_copy" ::= V "t" + 0 ;;
     G "ret_tree_copy$b" ::= V "t$b" ;;
     G "ret_tree_copy$e" ::= V "t$e") ;;
    RET) ;;
  ("$a" ::= V "bin" + 8 ;;
   ASSERT (V "bin$b" <=? V "bin" + 8 &&? V "bin" + 8 + 8 <=? V "bin$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "bin" + 0 ;;
   ASSERT (V "bin$b" <=? V "bin" + 0 &&? V "bin" + 0 + 8 <=? V "bin$e") ;;
   "b" ::= A "mem" (V "$a") ;;
   "b$b" ::= A "mbase" (V "$a") ;;
   "b$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "a" - V "b" <=? V "n") (
    CALL "text_grow" [V "bin" + 0, V "bin$b", V "bin$e", V "alc" + 0, V "alc$b", V "alc$e", BV.add 64 (V "n") 1] ;;
    WHEN (G "ret_text_grow" ==? 0) (
      ("t" ::= 0 ;;
       "t$b" ::= 0 ;;
       "t$e" ::= 0) ;;
      (G "ret_tree_copy" ::= V "t" + 0 ;;
       G "ret_tree_copy$b" ::= V "t$b" ;;
       G "ret_tree_copy$e" ::= V "t$e") ;;
      RET)) ;;
  ("$a" ::= V "bin" + 0 ;;
   ASSERT (V "bin$b" <=? V "bin" + 0 &&? V "bin" + 0 + 8 <=? V "bin$e") ;;
   "m" ::= A "mem" (V "$a") ;;
   "m$b" ::= A "mbase" (V "$a") ;;
   "m$e" ::= A "mend" (V "$a")) ;;
  ("t" ::= V "m" + (V "n" + 1) ;;
   "t$b" ::= V "m$b" ;;
   "t$e" ::= V "m$e") ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "bin" + 0 ;;
   ASSERT (V "bin$b" <=? V "bin" + 0 &&? V "bin" + 0 + 8 <=? V "bin$e") ;;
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
  CALL "memcpy" [V "m" + 0, V "m$b", V "m$e", V "str" + 0, V "str$b", V "str$e", V "n"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "m" + V "n" ;;
   ASSERT (V "m$b" <=? V "m" + V "n" &&? V "m" + V "n" + 1 <=? V "m$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_tree_copy" ::= V "m" + 0 ;;
   G "ret_tree_copy$b" ::= V "m$b" ;;
   G "ret_tree_copy$e" ::= V "m$e") ;;
  RET

def tree_textBody : Cmd :=
  WHEN (V "doc" !=? 0 &&? V "str" !=? 0) (
    CALL "tree_slots" [V "doc" + 0, V "doc$b", V "doc$e", 1] ;;
    ("v" ::= G "ret_tree_slots" + 0 ;;
     "v$b" ::= G "ret_tree_slots$b" ;;
     "v$e" ::= G "ret_tree_slots$e") ;;
    CALL "tree_copy" [V "doc" + 0, V "doc$b", V "doc$e", V "str" + 0, V "str$b", V "str$e", V "n"] ;;
    ("s" ::= G "ret_tree_copy" + 0 ;;
     "s$b" ::= G "ret_tree_copy$b" ;;
     "s$e" ::= G "ret_tree_copy$e") ;;
    WHEN (V "v" !=? 0 &&? V "s" !=? 0) (
      ("$v" ::= BV.bor 64 (BV.shl 64 (V "n") 8) 5 ;;
       "$a" ::= V "v" + 0 ;;
       ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 8 <=? V "v$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP) ;;
      ("$v" ::= V "s" ;;
       "$a" ::= V "v" + 8 ;;
       ASSERT (V "v$b" <=? V "v" + 8 &&? V "v" + 8 + 8 <=? V "v$e") ;;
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
      (G "ret_tree_text" ::= V "v" + 0 ;;
       G "ret_tree_text$b" ::= V "v$b" ;;
       G "ret_tree_text$e" ::= V "v$e") ;;
      RET)) ;;
  ("t" ::= 0 ;;
   "t$b" ::= 0 ;;
   "t$e" ::= 0) ;;
  (G "ret_tree_text" ::= V "t" + 0 ;;
   G "ret_tree_text$b" ::= V "t$b" ;;
   G "ret_tree_text$e" ::= V "t$e") ;;
  RET

/-- The tree pools of the library code: `tree_make` with the default
allocator, then `tree_text` of each NUL-separated segment of the input (an
empty input is one empty segment). Each copy's bytes and NUL fold into a
32-bit hash (`h * 31 + v`; 65535 for a NULL result); then the text chunks
are counted along their links. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_text_grow" : GVar), ("ret_slot_grow" : GVar), ("ret_tree_make" : GVar), ("ret_tree_make$b" : GVar), ("ret_tree_make$e" : GVar), ("ret_tree_slots" : GVar), ("ret_tree_slots$b" : GVar), ("ret_tree_slots$e" : GVar), ("ret_tree_copy" : GVar), ("ret_tree_copy$b" : GVar), ("ret_tree_copy$e" : GVar), ("ret_tree_text" : GVar), ("ret_tree_text$b" : GVar), ("ret_tree_text$e" : GVar), ("g_dalc" : GVar), ("g_dalc$b" : GVar), ("g_dalc$e" : GVar), ("h_kind" : GVar), ("h_h" : GVar), ("h_count" : GVar), ("h_links" : GVar), ("h_i" : GVar), ("h_j" : GVar), ("h_go" : GVar), ("h_c" : GVar), ("h_k" : GVar), ("h_t" : GVar), ("h_t$b" : GVar), ("h_t$e" : GVar), ("h_doc" : GVar), ("h_doc$b" : GVar), ("h_doc$e" : GVar), ("h_v" : GVar), ("h_v$b" : GVar), ("h_v$e" : GVar), ("h_s" : GVar), ("h_s$b" : GVar), ("h_s$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar)]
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
    (("tree_make", proc ["alcp", "alcp$b", "alcp$e"] ["doc", "doc$b", "doc$e", "cx", "cx$b", "cx$e", "t", "t$b", "t$e", "fn", "$a", "$v"] tree_makeBody) : PName × Proc),
    (("text_grow", proc ["bin", "bin$b", "bin$e", "alc", "alc$b", "alc$e", "len"] ["chunk", "chunk$b", "chunk$e", "cx", "cx$b", "cx$e", "t", "t$b", "t$e", "fn", "size", "x", "y", "$a", "$v"] text_growBody) : PName × Proc),
    (("slot_grow", proc ["bin", "bin$b", "bin$e", "alc", "alc$b", "alc$e", "count"] ["chunk", "chunk$b", "chunk$e", "cx", "cx$b", "cx$e", "t", "t$b", "t$e", "fn", "size", "x", "y", "$a", "$v"] slot_growBody) : PName × Proc),
    (("tree_slots", proc ["doc", "doc$b", "doc$e", "count"] [("bin" : Var), ("bin$b" : Var), ("bin$e" : Var), ("alc" : Var), ("alc$b" : Var), ("alc$e" : Var), ("a" : Var), ("a$b" : Var), ("a$e" : Var), ("b" : Var), ("b$b" : Var), ("b$e" : Var), ("v" : Var), ("v$b" : Var), ("v$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("$a" : Var), ("$v" : Var)] tree_slotsBody) : PName × Proc),
    (("tree_copy", proc ["doc", "doc$b", "doc$e", "str", "str$b", "str$e", "n"] [("bin" : Var), ("bin$b" : Var), ("bin$e" : Var), ("alc" : Var), ("alc$b" : Var), ("alc$e" : Var), ("a" : Var), ("a$b" : Var), ("a$e" : Var), ("b" : Var), ("b$b" : Var), ("b$e" : Var), ("m" : Var), ("m$b" : Var), ("m$e" : Var), ("t" : Var), ("t$b" : Var), ("t$e" : Var), ("$a" : Var), ("$v" : Var)] tree_copyBody) : PName × Proc),
    (("tree_text", proc ["doc", "doc$b", "doc$e", "str", "str$b", "str$e", "n"] ["v", "v$b", "v$e", "s", "s$b", "s$e", "t", "t$b", "t$e", "$a", "$v"] tree_textBody) : PName × Proc)]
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

/-- The harness's further assumption on the entry state (the API's
documented precondition, or room for what the harness allocates). -/
def contract : Assn := fun σ =>
  1 + (64) * σ.gv "$n" + 8192 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T853
