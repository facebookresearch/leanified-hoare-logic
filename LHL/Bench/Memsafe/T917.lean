/-
  memsafe benchmark `memsafe_917`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T917Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T917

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
  ((CALL "galloc" [3] ;;
    (G "g_lead" ::= G "ret_galloc" + 0 ;;
     G "g_lead$b" ::= G "ret_galloc$b" ;;
     G "g_lead$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 59 ;;
     "$a" ::= G "g_lead" + 0 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 0 &&? G "g_lead" + 0 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 35 ;;
     "$a" ::= G "g_lead" + 1 ;;
     ASSERT (G "g_lead$b" <=? G "g_lead" + 1 &&? G "g_lead" + 1 + 1 <=? G "g_lead$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [2] ;;
    (G "g_inl" ::= G "ret_galloc" + 0 ;;
     G "g_inl$b" ::= G "ret_galloc$b" ;;
     G "g_inl$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 59 ;;
     "$a" ::= G "g_inl" + 0 ;;
     ASSERT (G "g_inl$b" <=? G "g_inl" + 0 &&? G "g_inl" + 0 + 1 <=? G "g_inl$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   (CALL "galloc" [2] ;;
    (G "g_close" ::= G "ret_galloc" + 0 ;;
     G "g_close$b" ::= G "ret_galloc$b" ;;
     G "g_close$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 93 ;;
     "$a" ::= G "g_close" + 0 ;;
     ASSERT (G "g_close$b" <=? G "g_close" + 0 &&? G "g_close" + 0 + 1 <=? G "g_close$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [3] ;;
   (G "g_sep" ::= G "ret_galloc" + 0 ;;
    G "g_sep$b" ::= G "ret_galloc$b" ;;
    G "g_sep$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 61 ;;
    "$a" ::= G "g_sep" + 0 ;;
    ASSERT (G "g_sep$b" <=? G "g_sep" + 0 &&? G "g_sep" + 0 + 1 <=? G "g_sep$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 58 ;;
    "$a" ::= G "g_sep" + 1 ;;
    ASSERT (G "g_sep$b" <=? G "g_sep" + 1 &&? G "g_sep" + 1 + 1 <=? G "g_sep$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  CALL "malloc" [50] ;;
  (G "h_group" ::= G "ret_malloc" + 0 ;;
   G "h_group$b" ::= G "ret_malloc$b" ;;
   G "h_group$e" ::= G "ret_malloc$e") ;;
  CALL "malloc" [50] ;;
  (G "h_key" ::= G "ret_malloc" + 0 ;;
   G "h_key$b" ::= G "ret_malloc$b" ;;
   G "h_key$e" ::= G "ret_malloc$e") ;;
  CALL "memchr" [G "$in" + 0, G "$in$b", G "$in$e", 0, G "$n"] ;;
  IF (G "ret_memchr" ==? 0) (
    G "h_kind" ::= 0) (
    CALL "strlen" [G "$in" + 0, G "$in$b", G "$in$e"] ;;
    G "h_len" ::= G "ret_strlen" ;;
    CALL "skip_blank" [G "$in" + 0, G "$in$b", G "$in$e"] ;;
    CALL "trim_right" [G "ret_skip_blank" + 0, G "ret_skip_blank$b", G "ret_skip_blank$e", G "$in" + G "h_len", G "$in$b", G "$in$e"] ;;
    (G "h_start" ::= G "ret_trim_right" + 0 ;;
     G "h_start$b" ::= G "ret_trim_right$b" ;;
     G "h_start$e" ::= G "ret_trim_right$e") ;;
    ("$a" ::= G "h_start" + 0 ;;
     ASSERT (G "h_start$b" <=? G "h_start" + 0 &&? G "h_start" + 0 + 1 <=? G "h_start$e") ;;
     G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
    CALL "find_char" [G "g_lead" + 0, G "g_lead$b", G "g_lead$e", G "h_c"] ;;
    IF (G "ret_find_char" !=? 0) (
      G "h_kind" ::= 1) (
      ("$a" ::= G "h_start" + 0 ;;
       ASSERT (G "h_start$b" <=? G "h_start" + 0 &&? G "h_start" + 0 + 1 <=? G "h_start$e") ;;
       G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (G "h_c" ==? 91) (
        CALL "find_stop" [G "h_start" + 1, G "h_start$b", G "h_start$e", G "g_close" + 0, G "g_close$b", G "g_close$e"] ;;
        (G "h_e" ::= G "ret_find_stop" + 0 ;;
         G "h_e$b" ::= G "ret_find_stop$b" ;;
         G "h_e$e" ::= G "ret_find_stop$e") ;;
        ("$a" ::= G "h_e" + 0 ;;
         ASSERT (G "h_e$b" <=? G "h_e" + 0 &&? G "h_e" + 0 + 1 <=? G "h_e$e") ;;
         G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (G "h_c" ==? 93) (
          ("$v" ::= 0 ;;
           "$a" ::= G "h_e" + 0 ;;
           ASSERT (G "h_e$b" <=? G "h_e" + 0 &&? G "h_e" + 0 + 1 <=? G "h_e$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          CALL "copy_bounded" [G "h_group" + 0, G "h_group$b", G "h_group$e", G "h_start" + 1, G "h_start$b", G "h_start$e", 50] ;;
          G "h_kind" ::= 2) (
          G "h_kind" ::= 3)) (
        CALL "find_stop" [G "h_start" + 0, G "h_start$b", G "h_start$e", G "g_sep" + 0, G "g_sep$b", G "g_sep$e"] ;;
        (G "h_e" ::= G "ret_find_stop" + 0 ;;
         G "h_e$b" ::= G "ret_find_stop$b" ;;
         G "h_e$e" ::= G "ret_find_stop$e") ;;
        G "h_eq" ::= 0 ;;
        ("$a" ::= G "h_e" + 0 ;;
         ASSERT (G "h_e$b" <=? G "h_e" + 0 &&? G "h_e" + 0 + 1 <=? G "h_e$e") ;;
         G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (G "h_c" ==? 61) (
          G "h_eq" ::= 1) (
          ("$a" ::= G "h_e" + 0 ;;
           ASSERT (G "h_e$b" <=? G "h_e" + 0 &&? G "h_e" + 0 + 1 <=? G "h_e$e") ;;
           G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (G "h_c" ==? 58) (G "h_eq" ::= 1)) ;;
        IF (G "h_eq" ==? 1) (
          ("$v" ::= 0 ;;
           "$a" ::= G "h_e" + 0 ;;
           ASSERT (G "h_e$b" <=? G "h_e" + 0 &&? G "h_e" + 0 + 1 <=? G "h_e$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          CALL "trim_right" [G "h_start" + 0, G "h_start$b", G "h_start$e", G "h_e" + 0, G "h_e$b", G "h_e$e"] ;;
          (G "h_name" ::= G "ret_trim_right" + 0 ;;
           G "h_name$b" ::= G "ret_trim_right$b" ;;
           G "h_name$e" ::= G "ret_trim_right$e") ;;
          (G "h_val" ::= G "h_e" + 1 ;;
           G "h_val$b" ::= G "h_e$b" ;;
           G "h_val$e" ::= G "h_e$e") ;;
          CALL "find_stop" [G "h_val" + 0, G "h_val$b", G "h_val$e", 0, 0, 0] ;;
          (G "h_e" ::= G "ret_find_stop" + 0 ;;
           G "h_e$b" ::= G "ret_find_stop$b" ;;
           G "h_e$e" ::= G "ret_find_stop$e") ;;
          ("$v" ::= 0 ;;
           "$a" ::= G "h_e" + 0 ;;
           ASSERT (G "h_e$b" <=? G "h_e" + 0 &&? G "h_e" + 0 + 1 <=? G "h_e$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          CALL "skip_blank" [G "h_val" + 0, G "h_val$b", G "h_val$e"] ;;
          (G "h_val" ::= G "ret_skip_blank" + 0 ;;
           G "h_val$b" ::= G "ret_skip_blank$b" ;;
           G "h_val$e" ::= G "ret_skip_blank$e") ;;
          CALL "trim_right" [G "h_val" + 0, G "h_val$b", G "h_val$e", G "h_e" + 0, G "h_e$b", G "h_e$e"] ;;
          CALL "copy_bounded" [G "h_key" + 0, G "h_key$b", G "h_key$e", G "h_name" + 0, G "h_name$b", G "h_name$e", 50] ;;
          G "h_kind" ::= 4) (
          G "h_kind" ::= 5))))

def is_blankBody : Cmd :=
  IF (V "c" ==? 32 ||? V "c" >=? 9 &&? V "c" <=? 13) (
    G "ret_is_blank" ::= 1 ;;
    RET) (
    G "ret_is_blank" ::= 0 ;;
    RET)

def find_charBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  (G "ret_find_char" ::= 0 ;;
   G "ret_find_char$b" ::= 0 ;;
   G "ret_find_char$e" ::= 0) ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? BV.cast 8 (V "c")) (
      (G "ret_find_char" ::= V "s" + V "i" ;;
       G "ret_find_char$b" ::= V "s$b" ;;
       G "ret_find_char$e" ::= V "s$e") ;;
      "go" ::= 0) (
      IF (V "x" ==? 0) ("go" ::= 0) ("i" ::= BV.add 64 (V "i") 1)))

def trim_rightBody : Cmd :=
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "s" <? V "e") (
      ("e" ::= V "e" + -1 ;;
       "e$b" ::= V "e$b" ;;
       "e$e" ::= V "e$e") ;;
      ("$a" ::= V "e" + 0 ;;
       ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      CALL "is_blank" [V "c"] ;;
      IF (G "ret_is_blank" !=? 0) (
        "$v" ::= 0 ;;
        "$a" ::= V "e" + 0 ;;
        ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        "go" ::= 0)) (
      "go" ::= 0)) ;;
  (G "ret_trim_right" ::= V "s" + 0 ;;
   G "ret_trim_right$b" ::= V "s$b" ;;
   G "ret_trim_right$e" ::= V "s$e") ;;
  RET

def skip_blankBody : Cmd :=
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" ==? 0) (
      "go" ::= 0) (
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      CALL "is_blank" [V "c"] ;;
      IF (G "ret_is_blank" ==? 0) (
        "go" ::= 0) (
        "s" ::= V "s" + 1 ;;
        "s$b" ::= V "s$b" ;;
        "s$e" ::= V "s$e"))) ;;
  (G "ret_skip_blank" ::= V "s" + 0 ;;
   G "ret_skip_blank$b" ::= V "s$b" ;;
   G "ret_skip_blank$e" ::= V "s$e") ;;
  RET

def find_stopBody : Cmd :=
  "prev_blank" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" ==? 0) (
      "go" ::= 0) (
      "hit" ::= 0 ;;
      WHEN (V "stops" !=? 0) (
        ("$a" ::= V "s" + 0 ;;
         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        CALL "find_char" [V "stops" + 0, V "stops$b", V "stops$e", V "c"] ;;
        WHEN (G "ret_find_char" !=? 0) ("hit" ::= 1)) ;;
      WHEN (V "hit" ==? 0 &&? V "prev_blank" !=? 0) (
        ("$a" ::= V "s" + 0 ;;
         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        CALL "find_char" [G "g_inl" + 0, G "g_inl$b", G "g_inl$e", V "c"] ;;
        WHEN (G "ret_find_char" !=? 0) ("hit" ::= 1)) ;;
      IF (V "hit" ==? 1) (
        "go" ::= 0) (
        ("$a" ::= V "s" + 0 ;;
         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        CALL "is_blank" [V "c"] ;;
        "prev_blank" ::= G "ret_is_blank" ;;
        "s" ::= V "s" + 1 ;;
        "s$b" ::= V "s$b" ;;
        "s$e" ::= V "s$e"))) ;;
  (G "ret_find_stop" ::= V "s" + 0 ;;
   G "ret_find_stop$b" ::= V "s$b" ;;
   G "ret_find_stop$e" ::= V "s$e") ;;
  RET

def copy_boundedBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "i" <? BV.sub 64 (V "size") 1) (
      ("$a" ::= V "src" + V "i" ;;
       ASSERT (V "src$b" <=? V "src" + V "i" &&? V "src" + V "i" + 1 <=? V "src$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" !=? 0) (
        ("$a" ::= V "src" + V "i" ;;
         ASSERT (V "src$b" <=? V "src" + V "i" &&? V "src" + V "i" + 1 <=? V "src$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        ("$v" ::= V "c" ;;
         "$a" ::= V "dst" + V "i" ;;
         ASSERT (V "dst$b" <=? V "dst" + V "i" &&? V "dst" + V "i" + 1 <=? V "dst$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "i" ::= BV.add 64 (V "i") 1) (
        "go" ::= 0)) (
      "go" ::= 0)) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "dst" + V "i" ;;
   ASSERT (V "dst$b" <=? V "dst" + V "i" &&? V "dst" + V "i" + 1 <=? V "dst$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (G "ret_copy_bounded" ::= V "dst" + 0 ;;
   G "ret_copy_bounded$b" ::= V "dst$b" ;;
   G "ret_copy_bounded$e" ::= V "dst$e") ;;
  RET

/-- The string helpers of the library code on one line, in the order the line
loop applies them: trim the line, then either split a header `[g]` (the name
copied into a 50-byte buffer) or split an entry `key=value` (both sides
trimmed, the value's trailing remark cut, the key copied into a 50-byte
buffer). The line is the input up to its first NUL, changed in place; an
input with no NUL byte is not read. The two buffers are heap objects. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_is_blank" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("ret_trim_right" : GVar), ("ret_trim_right$b" : GVar), ("ret_trim_right$e" : GVar), ("ret_skip_blank" : GVar), ("ret_skip_blank$b" : GVar), ("ret_skip_blank$e" : GVar), ("ret_find_stop" : GVar), ("ret_find_stop$b" : GVar), ("ret_find_stop$e" : GVar), ("ret_copy_bounded" : GVar), ("ret_copy_bounded$b" : GVar), ("ret_copy_bounded$e" : GVar), ("g_lead" : GVar), ("g_lead$b" : GVar), ("g_lead$e" : GVar), ("g_inl" : GVar), ("g_inl$b" : GVar), ("g_inl$e" : GVar), ("g_close" : GVar), ("g_close$b" : GVar), ("g_close$e" : GVar), ("g_sep" : GVar), ("g_sep$b" : GVar), ("g_sep$e" : GVar), ("h_kind" : GVar), ("h_len" : GVar), ("h_c" : GVar), ("h_eq" : GVar), ("h_group" : GVar), ("h_group$b" : GVar), ("h_group$e" : GVar), ("h_key" : GVar), ("h_key$b" : GVar), ("h_key$e" : GVar), ("h_start" : GVar), ("h_start$b" : GVar), ("h_start$e" : GVar), ("h_e" : GVar), ("h_e$b" : GVar), ("h_e$e" : GVar), ("h_name" : GVar), ("h_name$b" : GVar), ("h_name$e" : GVar), ("h_val" : GVar), ("h_val$b" : GVar), ("h_val$e" : GVar)]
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
    (("is_blank", proc ["c"] ["$a", "$v"] is_blankBody) : PName × Proc),
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["i", "x", "go", "$a", "$v"] find_charBody) : PName × Proc),
    (("trim_right", proc ["s", "s$b", "s$e", "e", "e$b", "e$e"] ["c", "go", "$a", "$v"] trim_rightBody) : PName × Proc),
    (("skip_blank", proc ["s", "s$b", "s$e"] ["c", "go", "$a", "$v"] skip_blankBody) : PName × Proc),
    (("find_stop", proc ["s", "s$b", "s$e", "stops", "stops$b", "stops$e"] ["c", "go", "hit", "prev_blank", "$a", "$v"] find_stopBody) : PName × Proc),
    (("copy_bounded", proc ["dst", "dst$b", "dst$e", "src", "src$b", "src$e", "size"] ["i", "c", "go", "$a", "$v"] copy_boundedBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T917
