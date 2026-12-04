/-
  memsafe benchmark `memsafe_126`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T126Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T126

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
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_l" ::= 0 + V "x" % 5 ;;
    WHEN (G "$n" - 1 <? G "h_l") (G "h_l" ::= G "$n" - 1) ;;
    G "h_k" ::= G "$n" - 1 - G "h_l" ;;
    CALL "make_text" [G "$in" + 1, G "$in$b", G "$in$e", G "h_l"] ;;
    (G "h_nd" ::= G "ret_make_text" + 0 ;;
     G "h_nd$b" ::= G "ret_make_text$b" ;;
     G "h_nd$e" ::= G "ret_make_text$e") ;;
    CALL "make_text" [G "$in" + (1 + G "h_l"), G "$in$b", G "$in$e", G "h_k"] ;;
    (G "h_hs" ::= G "ret_make_text" + 0 ;;
     G "h_hs$b" ::= G "ret_make_text$b" ;;
     G "h_hs$e" ::= G "ret_make_text$e") ;;
    IF (G "h_nd" ==? 0 ||? G "h_hs" ==? 0) (
      G "h_nomem" ::= 1) (
      CALL "find_sub" [G "h_hs" + 0, G "h_hs$b", G "h_hs$e", G "h_nd" + 0, G "h_nd$b", G "h_nd$e"] ;;
      IF (G "ret_find_sub" ==? 0) (G "h_r" ::= -1) (G "h_r" ::= G "ret_find_sub" - G "h_hs")))

def find_subBody : Cmd :=
  ("$a" ::= V "n" + 0 ;;
   ASSERT (V "n$b" <=? V "n" + 0 &&? V "n" + 0 + 1 <=? V "n$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) (
    (G "ret_find_sub" ::= V "h" + 0 ;;
     G "ret_find_sub$b" ::= V "h$b" ;;
     G "ret_find_sub$e" ::= V "h$e") ;;
    RET) ;;
  ("$a" ::= V "n" + 0 ;;
   ASSERT (V "n$b" <=? V "n" + 0 &&? V "n" + 0 + 1 <=? V "n$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  CALL "find_char" [V "h" + 0, V "h$b", V "h$e", V "x"] ;;
  ("h" ::= G "ret_find_char" + 0 ;;
   "h$b" ::= G "ret_find_char$b" ;;
   "h$e" ::= G "ret_find_char$e") ;;
  WHEN (V "h" ==? 0) (
    (G "ret_find_sub" ::= V "h" + 0 ;;
     G "ret_find_sub$b" ::= V "h$b" ;;
     G "ret_find_sub$e" ::= V "h$e") ;;
    RET) ;;
  ("$a" ::= V "n" + 1 ;;
   ASSERT (V "n$b" <=? V "n" + 1 &&? V "n" + 1 + 1 <=? V "n$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) (
    (G "ret_find_sub" ::= V "h" + 0 ;;
     G "ret_find_sub$b" ::= V "h$b" ;;
     G "ret_find_sub$e" ::= V "h$e") ;;
    RET) ;;
  ("$a" ::= V "h" + 1 ;;
   ASSERT (V "h$b" <=? V "h" + 1 &&? V "h" + 1 + 1 <=? V "h$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) (
    (G "ret_find_sub" ::= 0 ;;
     G "ret_find_sub$b" ::= 0 ;;
     G "ret_find_sub$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "n" + 2 ;;
   ASSERT (V "n$b" <=? V "n" + 2 &&? V "n" + 2 + 1 <=? V "n$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) (
    CALL "sub_match2" [V "h" + 0, V "h$b", V "h$e", V "n" + 0, V "n$b", V "n$e"] ;;
    (G "ret_find_sub" ::= G "ret_sub_match2" + 0 ;;
     G "ret_find_sub$b" ::= G "ret_sub_match2$b" ;;
     G "ret_find_sub$e" ::= G "ret_sub_match2$e") ;;
    RET) ;;
  ("$a" ::= V "h" + 2 ;;
   ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 1 <=? V "h$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) (
    (G "ret_find_sub" ::= 0 ;;
     G "ret_find_sub$b" ::= 0 ;;
     G "ret_find_sub$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "n" + 3 ;;
   ASSERT (V "n$b" <=? V "n" + 3 &&? V "n" + 3 + 1 <=? V "n$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) (
    CALL "sub_match3" [V "h" + 0, V "h$b", V "h$e", V "n" + 0, V "n$b", V "n$e"] ;;
    (G "ret_find_sub" ::= G "ret_sub_match3" + 0 ;;
     G "ret_find_sub$b" ::= G "ret_sub_match3$b" ;;
     G "ret_find_sub$e" ::= G "ret_sub_match3$e") ;;
    RET) ;;
  ("$a" ::= V "h" + 3 ;;
   ASSERT (V "h$b" <=? V "h" + 3 &&? V "h" + 3 + 1 <=? V "h$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) (
    (G "ret_find_sub" ::= 0 ;;
     G "ret_find_sub$b" ::= 0 ;;
     G "ret_find_sub$e" ::= 0) ;;
    RET) ;;
  ("$a" ::= V "n" + 4 ;;
   ASSERT (V "n$b" <=? V "n" + 4 &&? V "n" + 4 + 1 <=? V "n$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" ==? 0) (
    CALL "sub_match4" [V "h" + 0, V "h$b", V "h$e", V "n" + 0, V "n$b", V "n$e"] ;;
    (G "ret_find_sub" ::= G "ret_sub_match4" + 0 ;;
     G "ret_find_sub$b" ::= G "ret_sub_match4$b" ;;
     G "ret_find_sub$e" ::= G "ret_sub_match4$e") ;;
    RET) ;;
  CALL "sub_match_long" [V "h" + 0, V "h$b", V "h$e", V "n" + 0, V "n$b", V "n$e"] ;;
  (G "ret_find_sub" ::= G "ret_sub_match_long" + 0 ;;
   G "ret_find_sub$b" ::= G "ret_sub_match_long$b" ;;
   G "ret_find_sub$e" ::= G "ret_sub_match_long$e") ;;
  RET

def sub_match2Body : Cmd :=
  ("$a" ::= V "n" + 0 ;;
   ASSERT (V "n$b" <=? V "n" + 0 &&? V "n" + 0 + 1 <=? V "n$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "n" + 1 ;;
   ASSERT (V "n$b" <=? V "n" + 1 &&? V "n" + 1 + 1 <=? V "n$e") ;;
   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  "nw" ::= BV.cast 16 (BV.bor 32 (BV.shl 32 (V "a") 8) (V "b")) ;;
  ("$a" ::= V "h" + 0 ;;
   ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "h" + 1 ;;
   ASSERT (V "h$b" <=? V "h" + 1 &&? V "h" + 1 + 1 <=? V "h$e") ;;
   "b" ::= A "mem" (V "$a") + 256 * 0) ;;
  "hw" ::= BV.cast 16 (BV.bor 32 (BV.shl 32 (V "a") 8) (V "b")) ;;
  ("h" ::= V "h" + 1 ;;
   "h$b" ::= V "h$b" ;;
   "h$e" ::= V "h$e") ;;
  ("go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "h" + 0 ;;
      ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" !=? 0 &&? V "hw" !=? V "nw") (
       ("h" ::= V "h" + 1 ;;
        "h$b" ::= V "h$b" ;;
        "h$e" ::= V "h$e") ;;
       ("$a" ::= V "h" + 0 ;;
        ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "hw" ::= BV.cast 16 (BV.bor 32 (BV.shl 32 (V "hw") 8) (V "x"))) (
       "go" ::= 0))) ;;
  ("$a" ::= V "h" + 0 ;;
   ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "x" !=? 0) (
    ("h" ::= V "h" + (Expr.lit (-1)) ;;
     "h$b" ::= V "h$b" ;;
     "h$e" ::= V "h$e") ;;
    (G "ret_sub_match2" ::= V "h" + 0 ;;
     G "ret_sub_match2$b" ::= V "h$b" ;;
     G "ret_sub_match2$e" ::= V "h$e") ;;
    RET) (
    (G "ret_sub_match2" ::= 0 ;;
     G "ret_sub_match2$b" ::= 0 ;;
     G "ret_sub_match2$e" ::= 0) ;;
    RET)

def sub_match3Body : Cmd :=
  (("$a" ::= V "n" + 0 ;;
    ASSERT (V "n$b" <=? V "n" + 0 &&? V "n" + 0 + 1 <=? V "n$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "n" + 1 ;;
    ASSERT (V "n$b" <=? V "n" + 1 &&? V "n" + 1 + 1 <=? V "n$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "n" + 2 ;;
    ASSERT (V "n$b" <=? V "n" + 2 &&? V "n" + 2 + 1 <=? V "n$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   "nw" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (V "a") 24) (BV.shl 32 (V "b") 16)) (BV.shl 32 (V "c") 8)) ;;
  (("$a" ::= V "h" + 0 ;;
    ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "h" + 1 ;;
    ASSERT (V "h$b" <=? V "h" + 1 &&? V "h" + 1 + 1 <=? V "h$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "h" + 2 ;;
    ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 1 <=? V "h$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   "hw" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (V "a") 24) (BV.shl 32 (V "b") 16)) (BV.shl 32 (V "c") 8)) ;;
  ("h" ::= V "h" + 2 ;;
   "h$b" ::= V "h$b" ;;
   "h$e" ::= V "h$e") ;;
  ("go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "h" + 0 ;;
      ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" !=? 0 &&? V "hw" !=? V "nw") (
       ("h" ::= V "h" + 1 ;;
        "h$b" ::= V "h$b" ;;
        "h$e" ::= V "h$e") ;;
       ("$a" ::= V "h" + 0 ;;
        ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "hw" ::= BV.shl 32 (BV.bor 32 (V "hw") (V "x")) 8) (
       "go" ::= 0))) ;;
  ("$a" ::= V "h" + 0 ;;
   ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "x" !=? 0) (
    ("h" ::= V "h" + (Expr.lit (-2)) ;;
     "h$b" ::= V "h$b" ;;
     "h$e" ::= V "h$e") ;;
    (G "ret_sub_match3" ::= V "h" + 0 ;;
     G "ret_sub_match3$b" ::= V "h$b" ;;
     G "ret_sub_match3$e" ::= V "h$e") ;;
    RET) (
    (G "ret_sub_match3" ::= 0 ;;
     G "ret_sub_match3$b" ::= 0 ;;
     G "ret_sub_match3$e" ::= 0) ;;
    RET)

def sub_match4Body : Cmd :=
  (("$a" ::= V "n" + 0 ;;
    ASSERT (V "n$b" <=? V "n" + 0 &&? V "n" + 0 + 1 <=? V "n$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "n" + 1 ;;
    ASSERT (V "n$b" <=? V "n" + 1 &&? V "n" + 1 + 1 <=? V "n$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "n" + 2 ;;
    ASSERT (V "n$b" <=? V "n" + 2 &&? V "n" + 2 + 1 <=? V "n$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "n" + 3 ;;
    ASSERT (V "n$b" <=? V "n" + 3 &&? V "n" + 3 + 1 <=? V "n$e") ;;
    "d" ::= A "mem" (V "$a") + 256 * 0) ;;
   "nw" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (V "a") 24) (BV.shl 32 (V "b") 16)) (BV.shl 32 (V "c") 8)) (V "d")) ;;
  (("$a" ::= V "h" + 0 ;;
    ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "h" + 1 ;;
    ASSERT (V "h$b" <=? V "h" + 1 &&? V "h" + 1 + 1 <=? V "h$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "h" + 2 ;;
    ASSERT (V "h$b" <=? V "h" + 2 &&? V "h" + 2 + 1 <=? V "h$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "h" + 3 ;;
    ASSERT (V "h$b" <=? V "h" + 3 &&? V "h" + 3 + 1 <=? V "h$e") ;;
    "d" ::= A "mem" (V "$a") + 256 * 0) ;;
   "hw" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.shl 32 (V "a") 24) (BV.shl 32 (V "b") 16)) (BV.shl 32 (V "c") 8)) (V "d")) ;;
  ("h" ::= V "h" + 3 ;;
   "h$b" ::= V "h$b" ;;
   "h$e" ::= V "h$e") ;;
  ("go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     ("$a" ::= V "h" + 0 ;;
      ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" !=? 0 &&? V "hw" !=? V "nw") (
       ("h" ::= V "h" + 1 ;;
        "h$b" ::= V "h$b" ;;
        "h$e" ::= V "h$e") ;;
       ("$a" ::= V "h" + 0 ;;
        ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "hw" ::= BV.bor 32 (BV.shl 32 (V "hw") 8) (V "x")) (
       "go" ::= 0))) ;;
  ("$a" ::= V "h" + 0 ;;
   ASSERT (V "h$b" <=? V "h" + 0 &&? V "h" + 0 + 1 <=? V "h$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "x" !=? 0) (
    ("h" ::= V "h" + (Expr.lit (-3)) ;;
     "h$b" ::= V "h$b" ;;
     "h$e" ::= V "h$e") ;;
    (G "ret_sub_match4" ::= V "h" + 0 ;;
     G "ret_sub_match4$b" ::= V "h$b" ;;
     G "ret_sub_match4$e" ::= V "h$e") ;;
    RET) (
    (G "ret_sub_match4" ::= 0 ;;
     G "ret_sub_match4$b" ::= 0 ;;
     G "ret_sub_match4$e" ::= 0) ;;
    RET)

def sub_match_longBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [32] ;;
    "bs" ::= G "ret_alloca" + 0 ;;
    "bs$b" ::= G "ret_alloca$b" ;;
    "bs$e" ::= G "ret_alloca$e") ;;
   (("$v" ::= 0 ;;
     "$a" ::= V "bs" + 0 ;;
     ASSERT (V "bs$b" <=? V "bs" + 0 &&? V "bs" + 0 + 8 <=? V "bs$e") ;;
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
     "$a" ::= V "bs" + 8 ;;
     ASSERT (V "bs$b" <=? V "bs" + 8 &&? V "bs" + 8 + 8 <=? V "bs$e") ;;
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
     "$a" ::= V "bs" + 16 ;;
     ASSERT (V "bs$b" <=? V "bs" + 16 &&? V "bs" + 16 + 8 <=? V "bs$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "$v" ::= 0 ;;
    "$a" ::= V "bs" + 24 ;;
    ASSERT (V "bs$b" <=? V "bs" + 24 &&? V "bs" + 24 + 8 <=? V "bs$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "alloca" [2048] ;;
   ("sh" ::= G "ret_alloca" + 0 ;;
    "sh$b" ::= G "ret_alloca$b" ;;
    "sh$e" ::= G "ret_alloca$e") ;;
   "l" ::= 0 ;;
   "more" ::= 1 ;;
   WHILE (V "more" ==? 1) (
     ("$a" ::= V "n" + V "l" ;;
      ASSERT (V "n$b" <=? V "n" + V "l" &&? V "n" + V "l" + 1 <=? V "n$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 0) (
       "more" ::= 0) (
       ("$a" ::= V "h" + V "l" ;;
        ASSERT (V "h$b" <=? V "h" + V "l" &&? V "h" + V "l" + 1 <=? V "h$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "x" ==? 0) (
         "more" ::= 0) (
         ("$a" ::= V "n" + V "l" ;;
          ASSERT (V "n$b" <=? V "n" + V "l" &&? V "n" + V "l" + 1 <=? V "n$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         (("$a" ::= V "bs" + 8 * (V "x" / 64) ;;
           ASSERT (V "bs$b" <=? V "bs" + 8 * (V "x" / 64) &&? V "bs" + 8 * (V "x" / 64) + 8 <=? V "bs$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
          "$v" ::= BV.bor 64 (V "w") (BV.shl 64 1 (V "x" % 64)) ;;
          "$a" ::= V "bs" + 8 * (V "x" / 64) ;;
          ASSERT (V "bs$b" <=? V "bs" + 8 * (V "x" / 64) &&? V "bs" + 8 * (V "x" / 64) + 8 <=? V "bs$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
          "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
          "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
          "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
          SKIP) ;;
         ("$a" ::= V "n" + V "l" ;;
          ASSERT (V "n$b" <=? V "n" + V "l" &&? V "n" + V "l" + 1 <=? V "n$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("$v" ::= BV.add 64 (V "l") 1 ;;
          "$a" ::= V "sh" + 8 * V "x" ;;
          ASSERT (V "sh$b" <=? V "sh" + 8 * V "x" &&? V "sh" + 8 * V "x" + 8 <=? V "sh$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
          "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
          "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
          "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
          SKIP) ;;
         "l" ::= BV.add 64 (V "l") 1))) ;;
   ("$a" ::= V "n" + V "l" ;;
    ASSERT (V "n$b" <=? V "n" + V "l" &&? V "n" + V "l" + 1 <=? V "n$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "x" !=? 0) (
     (G "ret_sub_match_long" ::= 0 ;;
      G "ret_sub_match_long$b" ::= 0 ;;
      G "ret_sub_match_long$e" ::= 0) ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("ip" ::= 18446744073709551615 ;;
     "jp" ::= 0 ;;
     "k" ::= 1 ;;
     "p" ::= 1 ;;
     WHILE (BV.ult 64 (BV.add 64 (V "jp") (V "k")) (V "l")) (
       ("$a" ::= V "n" + BV.add 64 (V "ip") (V "k") ;;
        ASSERT (V "n$b" <=? V "n" + BV.add 64 (V "ip") (V "k") &&? V "n" + BV.add 64 (V "ip") (V "k") + 1 <=? V "n$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$a" ::= V "n" + BV.add 64 (V "jp") (V "k") ;;
        ASSERT (V "n$b" <=? V "n" + BV.add 64 (V "jp") (V "k") &&? V "n" + BV.add 64 (V "jp") (V "k") + 1 <=? V "n$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "x" ==? V "y") (
         IF (V "k" ==? V "p") (
           "jp" ::= BV.add 64 (V "jp") (V "p") ;;
           "k" ::= 1) (
           "k" ::= BV.add 64 (V "k") 1)) (
         ("$a" ::= V "n" + BV.add 64 (V "ip") (V "k") ;;
          ASSERT (V "n$b" <=? V "n" + BV.add 64 (V "ip") (V "k") &&? V "n" + BV.add 64 (V "ip") (V "k") + 1 <=? V "n$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("$a" ::= V "n" + BV.add 64 (V "jp") (V "k") ;;
          ASSERT (V "n$b" <=? V "n" + BV.add 64 (V "jp") (V "k") &&? V "n" + BV.add 64 (V "jp") (V "k") + 1 <=? V "n$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "y" <? V "x") (
           "jp" ::= BV.add 64 (V "jp") (V "k") ;;
           "k" ::= 1 ;;
           "p" ::= BV.sub 64 (V "jp") (V "ip")) (
           "ip" ::= V "jp" ;;
           "jp" ::= BV.add 64 (V "jp") 1 ;;
           "k" ::= 1 ;;
           "p" ::= 1)))) ;;
    "ms" ::= V "ip" ;;
    "p0" ::= V "p" ;;
    ("ip" ::= 18446744073709551615 ;;
     "jp" ::= 0 ;;
     "k" ::= 1 ;;
     "p" ::= 1 ;;
     WHILE (BV.ult 64 (BV.add 64 (V "jp") (V "k")) (V "l")) (
       ("$a" ::= V "n" + BV.add 64 (V "ip") (V "k") ;;
        ASSERT (V "n$b" <=? V "n" + BV.add 64 (V "ip") (V "k") &&? V "n" + BV.add 64 (V "ip") (V "k") + 1 <=? V "n$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$a" ::= V "n" + BV.add 64 (V "jp") (V "k") ;;
        ASSERT (V "n$b" <=? V "n" + BV.add 64 (V "jp") (V "k") &&? V "n" + BV.add 64 (V "jp") (V "k") + 1 <=? V "n$e") ;;
        "y" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "x" ==? V "y") (
         IF (V "k" ==? V "p") (
           "jp" ::= BV.add 64 (V "jp") (V "p") ;;
           "k" ::= 1) (
           "k" ::= BV.add 64 (V "k") 1)) (
         ("$a" ::= V "n" + BV.add 64 (V "ip") (V "k") ;;
          ASSERT (V "n$b" <=? V "n" + BV.add 64 (V "ip") (V "k") &&? V "n" + BV.add 64 (V "ip") (V "k") + 1 <=? V "n$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("$a" ::= V "n" + BV.add 64 (V "jp") (V "k") ;;
          ASSERT (V "n$b" <=? V "n" + BV.add 64 (V "jp") (V "k") &&? V "n" + BV.add 64 (V "jp") (V "k") + 1 <=? V "n$e") ;;
          "y" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "x" <? V "y") (
           "jp" ::= BV.add 64 (V "jp") (V "k") ;;
           "k" ::= 1 ;;
           "p" ::= BV.sub 64 (V "jp") (V "ip")) (
           "ip" ::= V "jp" ;;
           "jp" ::= BV.add 64 (V "jp") 1 ;;
           "k" ::= 1 ;;
           "p" ::= 1)))) ;;
    IF (BV.ult 64 (BV.add 64 (V "ms") 1) (BV.add 64 (V "ip") 1)) (
      "ms" ::= V "ip") (
      "p" ::= V "p0") ;;
    CALL "memcmp" [V "n" + 0, V "n$b", V "n$e", V "n" + V "p", V "n$b", V "n$e", BV.add 64 (V "ms") 1] ;;
    IF (G "ret_memcmp" !=? 0) (
      "mm0" ::= 0 ;;
      "t" ::= BV.sub 64 (BV.sub 64 (V "l") (V "ms")) 1 ;;
      IF (BV.ult 64 (V "t") (V "ms")) (
        "p" ::= BV.add 64 (V "ms") 1) (
        "p" ::= BV.add 64 (V "t") 1)) (
      "mm0" ::= BV.sub 64 (V "l") (V "p")) ;;
    "mm" ::= 0) ;;
   ("z" ::= V "h" + 0 ;;
    "z$b" ::= V "h$b" ;;
    "z$e" ::= V "h$e") ;;
   WHILE BExpr.tt (
     WHEN (BV.ult 64 (BV.cast 64 (V "z" - V "h")) (V "l")) (
       "ext" ::= BV.bor 64 (V "l") 63 ;;
       CALL "memchr" [V "z" + 0, V "z$b", V "z$e", 0, V "ext"] ;;
       ("z2" ::= G "ret_memchr" + 0 ;;
        "z2$b" ::= G "ret_memchr$b" ;;
        "z2$e" ::= G "ret_memchr$e") ;;
       IF (V "z2" !=? 0) (
         ("z" ::= V "z2" + 0 ;;
          "z$b" ::= V "z2$b" ;;
          "z$e" ::= V "z2$e") ;;
         WHEN (BV.ult 64 (BV.cast 64 (V "z" - V "h")) (V "l")) (
           (G "ret_sub_match_long" ::= 0 ;;
            G "ret_sub_match_long$b" ::= 0 ;;
            G "ret_sub_match_long$e" ::= 0) ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) (
         "z" ::= V "z" + V "ext" ;;
         "z$b" ::= V "z$b" ;;
         "z$e" ::= V "z$e")) ;;
     ("$a" ::= V "h" + BV.sub 64 (V "l") 1 ;;
      ASSERT (V "h$b" <=? V "h" + BV.sub 64 (V "l") 1 &&? V "h" + BV.sub 64 (V "l") 1 + 1 <=? V "h$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     (("$a" ::= V "bs" + 8 * (V "x" / 64) ;;
       ASSERT (V "bs$b" <=? V "bs" + 8 * (V "x" / 64) &&? V "bs" + 8 * (V "x" / 64) + 8 <=? V "bs$e") ;;
       "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      "t" ::= BV.band 64 (V "w") (BV.shl 64 1 (V "x" % 64))) ;;
     IF (V "t" !=? 0) (
       ("$a" ::= V "h" + BV.sub 64 (V "l") 1 ;;
        ASSERT (V "h$b" <=? V "h" + BV.sub 64 (V "l") 1 &&? V "h" + BV.sub 64 (V "l") 1 + 1 <=? V "h$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       ("$a" ::= V "sh" + 8 * V "x" ;;
        ASSERT (V "sh$b" <=? V "sh" + 8 * V "x" &&? V "sh" + 8 * V "x" + 8 <=? V "sh$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       "k" ::= BV.sub 64 (V "l") (V "t") ;;
       "go" ::= 1 ;;
       WHEN (V "k" !=? 0) (
         WHEN (BV.ult 64 (V "k") (V "mm")) ("k" ::= V "mm") ;;
         ("h" ::= V "h" + V "k" ;;
          "h$b" ::= V "h$b" ;;
          "h$e" ::= V "h$e") ;;
         "mm" ::= 0 ;;
         "go" ::= 0)) (
       ("h" ::= V "h" + V "l" ;;
        "h$b" ::= V "h$b" ;;
        "h$e" ::= V "h$e") ;;
       "mm" ::= 0 ;;
       "go" ::= 0) ;;
     WHEN (V "go" ==? 1) (
       IF (BV.ult 64 (V "mm") (BV.add 64 (V "ms") 1)) (
         "k" ::= BV.add 64 (V "ms") 1) (
         "k" ::= V "mm") ;;
       "more" ::= 1 ;;
       WHILE (V "more" ==? 1) (
         ("$a" ::= V "n" + V "k" ;;
          ASSERT (V "n$b" <=? V "n" + V "k" &&? V "n" + V "k" + 1 <=? V "n$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "x" ==? 0) (
           "more" ::= 0) (
           ("$a" ::= V "n" + V "k" ;;
            ASSERT (V "n$b" <=? V "n" + V "k" &&? V "n" + V "k" + 1 <=? V "n$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           ("$a" ::= V "h" + V "k" ;;
            ASSERT (V "h$b" <=? V "h" + V "k" &&? V "h" + V "k" + 1 <=? V "h$e") ;;
            "y" ::= A "mem" (V "$a") + 256 * 0) ;;
           IF (V "x" ==? V "y") ("k" ::= BV.add 64 (V "k") 1) ("more" ::= 0))) ;;
       ("$a" ::= V "n" + V "k" ;;
        ASSERT (V "n$b" <=? V "n" + V "k" &&? V "n" + V "k" + 1 <=? V "n$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "x" !=? 0) (
         ("h" ::= V "h" + BV.sub 64 (V "k") (V "ms") ;;
          "h$b" ::= V "h$b" ;;
          "h$e" ::= V "h$e") ;;
         "mm" ::= 0 ;;
         "go" ::= 0)) ;;
     WHEN (V "go" ==? 1) (
       "k" ::= BV.add 64 (V "ms") 1 ;;
       "more" ::= 1 ;;
       WHILE (V "more" ==? 1) (
         IF (BV.ult 64 (V "mm") (V "k")) (
           ("$a" ::= V "n" + BV.sub 64 (V "k") 1 ;;
            ASSERT (V "n$b" <=? V "n" + BV.sub 64 (V "k") 1 &&? V "n" + BV.sub 64 (V "k") 1 + 1 <=? V "n$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           ("$a" ::= V "h" + BV.sub 64 (V "k") 1 ;;
            ASSERT (V "h$b" <=? V "h" + BV.sub 64 (V "k") 1 &&? V "h" + BV.sub 64 (V "k") 1 + 1 <=? V "h$e") ;;
            "y" ::= A "mem" (V "$a") + 256 * 0) ;;
           IF (V "x" ==? V "y") ("k" ::= BV.sub 64 (V "k") 1) ("more" ::= 0)) (
           "more" ::= 0)) ;;
       WHEN (BV.ule 64 (V "k") (V "mm")) (
         (G "ret_sub_match_long" ::= V "h" + 0 ;;
          G "ret_sub_match_long$b" ::= V "h$b" ;;
          G "ret_sub_match_long$e" ::= V "h$e") ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("h" ::= V "h" + V "p" ;;
        "h$b" ::= V "h$b" ;;
        "h$e" ::= V "h$e") ;;
       "mm" ::= V "mm0"))) ;;
  G "stk_top" ::= V "$sp"

def find_charBody : Cmd :=
  CALL "char_or_end" [V "s" + 0, V "s$b", V "s$e", V "c"] ;;
  ("r" ::= G "ret_char_or_end" + 0 ;;
   "r$b" ::= G "ret_char_or_end$b" ;;
   "r$e" ::= G "ret_char_or_end$e") ;;
  ("$a" ::= V "r" + 0 ;;
   ASSERT (V "r$b" <=? V "r" + 0 &&? V "r" + 0 + 1 <=? V "r$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "x" ==? BV.cast 8 (V "c")) (
    (G "ret_find_char" ::= V "r" + 0 ;;
     G "ret_find_char$b" ::= V "r$b" ;;
     G "ret_find_char$e" ::= V "r$e") ;;
    RET) (
    (G "ret_find_char" ::= 0 ;;
     G "ret_find_char$b" ::= 0 ;;
     G "ret_find_char$e" ::= 0) ;;
    RET)

def char_or_endBody : Cmd :=
  "c" ::= BV.cast 8 (V "c") ;;
  WHEN (V "c" ==? 0) (
    CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
    ("s" ::= V "s" + G "ret_strlen" ;;
     "s$b" ::= V "s$b" ;;
     "s$e" ::= V "s$e") ;;
    (G "ret_char_or_end" ::= V "s" + 0 ;;
     G "ret_char_or_end$b" ::= V "s$b" ;;
     G "ret_char_or_end$e" ::= V "s$e") ;;
    RET) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? 0) (
      "go" ::= 0) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "x" ==? V "c") (
        "go" ::= 0) (
        "s" ::= V "s" + 1 ;;
        "s$b" ::= V "s$b" ;;
        "s$e" ::= V "s$e"))) ;;
  (G "ret_char_or_end" ::= V "s" + 0 ;;
   G "ret_char_or_end$b" ::= V "s$b" ;;
   G "ret_char_or_end$e" ::= V "s$e") ;;
  RET

def make_textBody : Cmd :=
  CALL "malloc" [BV.add 64 (V "k") 1] ;;
  ("t" ::= G "ret_malloc" + 0 ;;
   "t$b" ::= G "ret_malloc$b" ;;
   "t$e" ::= G "ret_malloc$e") ;;
  WHEN (V "t" ==? 0) (
    (G "ret_make_text" ::= 0 ;;
     G "ret_make_text$b" ::= 0 ;;
     G "ret_make_text$e" ::= 0) ;;
    RET) ;;
  CALL "memcpy" [V "t" + 0, V "t$b", V "t$e", V "p" + 0, V "p$b", V "p$e", V "k"] ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "t" + V "k" ;;
   ASSERT (V "t$b" <=? V "t" + V "k" &&? V "t" + V "k" + 1 <=? V "t$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_make_text" ::= V "t" + 0 ;;
   G "ret_make_text$b" ::= V "t$b" ;;
   G "ret_make_text$e" ::= V "t$e") ;;
  RET

/-- The string search of the library code with patterns of 0 to 4 bytes
(`l = in[0] % 5`, at most `n - 1`; a 0 among the bytes shortens a string):
the empty pattern, a single byte, and the rolling windows of 2, 3 and 4
bytes. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_find_sub" : GVar), ("ret_find_sub$b" : GVar), ("ret_find_sub$e" : GVar), ("ret_sub_match2" : GVar), ("ret_sub_match2$b" : GVar), ("ret_sub_match2$e" : GVar), ("ret_sub_match3" : GVar), ("ret_sub_match3$b" : GVar), ("ret_sub_match3$e" : GVar), ("ret_sub_match4" : GVar), ("ret_sub_match4$b" : GVar), ("ret_sub_match4$e" : GVar), ("ret_sub_match_long" : GVar), ("ret_sub_match_long$b" : GVar), ("ret_sub_match_long$e" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("ret_char_or_end" : GVar), ("ret_char_or_end$b" : GVar), ("ret_char_or_end$e" : GVar), ("ret_make_text" : GVar), ("ret_make_text$b" : GVar), ("ret_make_text$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_l" : GVar), ("h_k" : GVar), ("h_r" : GVar), ("h_nd" : GVar), ("h_nd$b" : GVar), ("h_nd$e" : GVar), ("h_hs" : GVar), ("h_hs$b" : GVar), ("h_hs$e" : GVar)]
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
    (("main", proc [] ["x", "$a", "$v"] mainBody) : PName × Proc),
    (("find_sub", proc ["h", "h$b", "h$e", "n", "n$b", "n$e"] ["x", "$a", "$v"] find_subBody) : PName × Proc),
    (("sub_match2", proc ["h", "h$b", "h$e", "n", "n$b", "n$e"] ["nw", "hw", "a", "b", "x", "go", "$a", "$v"] sub_match2Body) : PName × Proc),
    (("sub_match3", proc ["h", "h$b", "h$e", "n", "n$b", "n$e"] ["nw", "hw", "a", "b", "c", "x", "go", "$a", "$v"] sub_match3Body) : PName × Proc),
    (("sub_match4", proc ["h", "h$b", "h$e", "n", "n$b", "n$e"] ["nw", "hw", "a", "b", "c", "d", "x", "go", "$a", "$v"] sub_match4Body) : PName × Proc),
    (("sub_match_long", proc ["h", "h$b", "h$e", "n", "n$b", "n$e"] [("z" : Var), ("z$b" : Var), ("z$e" : Var), ("z2" : Var), ("z2$b" : Var), ("z2$e" : Var), ("bs" : Var), ("bs$b" : Var), ("bs$e" : Var), ("sh" : Var), ("sh$b" : Var), ("sh$e" : Var), ("ip" : Var), ("jp" : Var), ("k" : Var), ("p" : Var), ("ms" : Var), ("p0" : Var), ("mm" : Var), ("mm0" : Var), ("t" : Var), ("x" : Var), ("y" : Var), ("l" : Var), ("w" : Var), ("go" : Var), ("more" : Var), ("ext" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] sub_match_longBody) : PName × Proc),
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["r", "r$b", "r$e", "x", "$a", "$v"] find_charBody) : PName × Proc),
    (("char_or_end", proc ["s", "s$b", "s$e", "c"] ["x", "go", "$a", "$v"] char_or_endBody) : PName × Proc),
    (("make_text", proc ["p", "p$b", "p$e", "k"] ["t", "t$b", "t$e", "$a", "$v"] make_textBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T126
