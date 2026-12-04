/-
  memsafe benchmark `memsafe_001`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T001Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T001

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
   CALL "sb_open_view" [G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
   (G "h_buf" ::= G "ret_sb_open_view" + 0 ;;
    G "h_buf$b" ::= G "ret_sb_open_view$b" ;;
    G "h_buf$e" ::= G "ret_sb_open_view$e") ;;
   IF (G "h_buf" ==? 0) (
     G "h_stage" ::= 0) (
     CALL "sb_set_pos" [G "h_buf" + 0, G "h_buf$b", G "h_buf$e", 12] ;;
     IF (G "ret_sb_set_pos" !=? 0) (
       G "h_stage" ::= 1) (
       CALL "alloca" [8] ;;
       (G "h_name" ::= G "ret_alloca" + 0 ;;
        G "h_name$b" ::= G "ret_alloca$b" ;;
        G "h_name$e" ::= G "ret_alloca$e") ;;
       ("nul" ::= 0 ;;
        "nul$b" ::= 0 ;;
        "nul$e" ::= 0) ;;
       ("$v" ::= V "nul" ;;
        "$a" ::= G "h_name" + 0 ;;
        ASSERT (G "h_name$b" <=? G "h_name" + 0 &&? G "h_name" + 0 + 8 <=? G "h_name$e") ;;
        "mbase"⟦V "$a"⟧ ::= V "nul$b" ;;
        "mend"⟦V "$a"⟧ ::= V "nul$e" ;;
        "mem"⟦V "$a"⟧ ::= V "$v" ;;
        "mem"⟦V "$a" + 1⟧ ::= 0 ;;
        "mem"⟦V "$a" + 2⟧ ::= 0 ;;
        "mem"⟦V "$a" + 3⟧ ::= 0 ;;
        "mem"⟦V "$a" + 4⟧ ::= 0 ;;
        "mem"⟦V "$a" + 5⟧ ::= 0 ;;
        "mem"⟦V "$a" + 6⟧ ::= 0 ;;
        "mem"⟦V "$a" + 7⟧ ::= 0 ;;
        SKIP) ;;
       CALL "read_name" [G "h_buf" + 0, G "h_buf$b", G "h_buf$e", G "h_name" + 0, G "h_name$b", G "h_name$e", 1] ;;
       G "h_stage" ::= 2))) ;;
  G "stk_top" ::= V "$sp"

def inner_allocBody : Cmd :=
  WHEN (V "size" ==? 0) (
    ("nul" ::= 0 ;;
     "nul$b" ::= 0 ;;
     "nul$e" ::= 0) ;;
    (G "ret_inner_alloc" ::= V "nul" + 0 ;;
     G "ret_inner_alloc$b" ::= V "nul$b" ;;
     G "ret_inner_alloc$e" ::= V "nul$e") ;;
    RET) ;;
  CALL "malloc" [V "size"] ;;
  (G "ret_inner_alloc" ::= G "ret_malloc" + 0 ;;
   G "ret_inner_alloc$b" ::= G "ret_malloc$b" ;;
   G "ret_inner_alloc$e" ::= G "ret_malloc$e") ;;
  RET

def inner_reallocBody : Cmd :=
  CALL "realloc" [V "p" + 0, V "p$b", V "p$e", V "size"] ;;
  (G "ret_inner_realloc" ::= G "ret_realloc" + 0 ;;
   G "ret_inner_realloc$b" ::= G "ret_realloc$b" ;;
   G "ret_inner_realloc$e" ::= G "ret_realloc$e") ;;
  RET

def wrap_allocBody : Cmd :=
  CALL "inner_alloc" [V "size"] ;;
  (G "ret_wrap_alloc" ::= G "ret_inner_alloc" + 0 ;;
   G "ret_wrap_alloc$b" ::= G "ret_inner_alloc$b" ;;
   G "ret_wrap_alloc$e" ::= G "ret_inner_alloc$e") ;;
  RET

def wrap_reallocBody : Cmd :=
  CALL "inner_realloc" [V "ptr" + 0, V "ptr$b", V "ptr$e", V "size"] ;;
  (G "ret_wrap_realloc" ::= G "ret_inner_realloc" + 0 ;;
   G "ret_wrap_realloc$b" ::= G "ret_inner_realloc$b" ;;
   G "ret_wrap_realloc$e" ::= G "ret_inner_realloc$e") ;;
  RET

def wrap_freeBody : Cmd :=
  CALL "free" [V "ptr" + 0, V "ptr$b", V "ptr$e"]

def wrap_alloc_zeroBody : Cmd :=
  CALL "wrap_alloc" [V "size"] ;;
  ("p" ::= G "ret_wrap_alloc" + 0 ;;
   "p$b" ::= G "ret_wrap_alloc$b" ;;
   "p$e" ::= G "ret_wrap_alloc$e") ;;
  WHEN (V "p" !=? 0) (CALL "memset" [V "p" + 0, V "p$b", V "p$e", 0, V "size"]) ;;
  (G "ret_wrap_alloc_zero" ::= V "p" + 0 ;;
   G "ret_wrap_alloc_zero$b" ::= V "p$b" ;;
   G "ret_wrap_alloc_zero$e" ::= V "p$e") ;;
  RET

def sb_openBody : Cmd :=
  CALL "wrap_alloc_zero" [48] ;;
  ("buf" ::= G "ret_wrap_alloc_zero" + 0 ;;
   "buf$b" ::= G "ret_wrap_alloc_zero$b" ;;
   "buf$e" ::= G "ret_wrap_alloc_zero$e") ;;
  WHEN (V "buf" ==? 0) (
    (G "ret_sb_open" ::= V "buf" + 0 ;;
     G "ret_sb_open$b" ::= V "buf$b" ;;
     G "ret_sb_open$e" ::= V "buf$e") ;;
    RET) ;;
  ("$v" ::= 18446744073709551615 ;;
   "$a" ::= V "buf" + 40 ;;
   ASSERT (V "buf$b" <=? V "buf" + 40 &&? V "buf" + 40 + 8 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_sb_open" ::= V "buf" + 0 ;;
   G "ret_sb_open$b" ::= V "buf$b" ;;
   G "ret_sb_open$e" ::= V "buf$e") ;;
  RET

def sb_open_viewBody : Cmd :=
  ("nul" ::= 0 ;;
   "nul$b" ::= 0 ;;
   "nul$e" ::= 0) ;;
  WHEN (V "data" ==? 0 ||? V "data_n" ==? 0) (
    (G "ret_sb_open_view" ::= V "nul" + 0 ;;
     G "ret_sb_open_view$b" ::= V "nul$b" ;;
     G "ret_sb_open_view$e" ::= V "nul$e") ;;
    RET) ;;
  CALL "sb_open" [] ;;
  ("buf" ::= G "ret_sb_open" + 0 ;;
   "buf$b" ::= G "ret_sb_open$b" ;;
   "buf$e" ::= G "ret_sb_open$e") ;;
  WHEN (V "buf" ==? 0) (
    (G "ret_sb_open_view" ::= V "nul" + 0 ;;
     G "ret_sb_open_view$b" ::= V "nul$b" ;;
     G "ret_sb_open_view$e" ::= V "nul$e") ;;
    RET) ;;
  ("$v" ::= V "data" ;;
   "$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 8 <=? V "buf$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "data$b" ;;
   "mend"⟦V "$a"⟧ ::= V "data$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "data_n" ;;
   "$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_sb_open_view" ::= V "buf" + 0 ;;
   G "ret_sb_open_view$b" ::= V "buf$b" ;;
   G "ret_sb_open_view$e" ::= V "buf$e") ;;
  RET

def sb_dropBody : Cmd :=
  WHEN (V "buf" ==? 0) RET ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  CALL "wrap_free" [V "a" + 0, V "a$b", V "a$e"] ;;
  CALL "wrap_free" [V "buf" + 0, V "buf$b", V "buf$e"]

def sb_is_viewBody : Cmd :=
  WHEN (V "buf" ==? 0) (
    G "ret_sb_is_view" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 8 <=? V "buf$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "d" !=? 0) (
    ("$a" ::= V "buf" + 16 ;;
     ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
     "a" ::= A "mem" (V "$a") ;;
     "a$b" ::= A "mbase" (V "$a") ;;
     "a$e" ::= A "mend" (V "$a")) ;;
    WHEN (V "a" ==? 0) (
      G "ret_sb_is_view" ::= 1 ;;
      RET)) ;;
  G "ret_sb_is_view" ::= 0 ;;
  RET

def sb_compactBody : Cmd :=
  WHEN (V "buf" ==? 0) RET ;;
  CALL "sb_is_view" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
  WHEN (G "ret_sb_is_view" !=? 0) RET ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "a" ==? 0) RET ;;
  "prefix" ::= 0 ;;
  ("$a" ::= V "buf" + 40 ;;
   ASSERT (V "buf$b" <=? V "buf" + 40 &&? V "buf" + 40 + 8 <=? V "buf$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  IF (V "t" !=? 18446744073709551615) (
    ("$a" ::= V "buf" + 40 ;;
     ASSERT (V "buf$b" <=? V "buf" + 40 &&? V "buf" + 40 + 8 <=? V "buf$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$a" ::= V "buf" + 32 ;;
     ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
     "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    IF (V "t" <? V "o") (
      "$a" ::= V "buf" + 40 ;;
      ASSERT (V "buf$b" <=? V "buf" + 40 &&? V "buf" + 40 + 8 <=? V "buf$e") ;;
      "prefix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) (
      "$a" ::= V "buf" + 32 ;;
      ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
      "prefix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0))))))))) (
    "$a" ::= V "buf" + 32 ;;
    ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
    "prefix" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "prefix" ==? 0) RET ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "dsize" ::= BV.sub 64 (V "l") (V "prefix") ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
   "a2" ::= A "mem" (V "$a") ;;
   "a2$b" ::= A "mbase" (V "$a") ;;
   "a2$e" ::= A "mend" (V "$a")) ;;
  CALL "memmove" [V "a" + 0, V "a$b", V "a$e", V "a2" + V "prefix", V "a2$b", V "a2$e", V "dsize"] ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "a" ;;
   "$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 8 <=? V "buf$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "a$b" ;;
   "mend"⟦V "$a"⟧ ::= V "a$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "dsize" ;;
   "$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "buf" + 32 ;;
   ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.sub 64 (V "o") (V "prefix") ;;
   "$a" ::= V "buf" + 32 ;;
   ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "buf" + 40 ;;
   ASSERT (V "buf$b" <=? V "buf" + 40 &&? V "buf" + 40 + 8 <=? V "buf$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "t" !=? 18446744073709551615) (
    ("$a" ::= V "buf" + 40 ;;
     ASSERT (V "buf$b" <=? V "buf" + 40 &&? V "buf" + 40 + 8 <=? V "buf$e") ;;
     "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "$v" ::= BV.sub 64 (V "t") (V "prefix") ;;
    "$a" ::= V "buf" + 40 ;;
    ASSERT (V "buf$b" <=? V "buf" + 40 &&? V "buf" + 40 + 8 <=? V "buf$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP)

def sb_reserveBody : Cmd :=
  WHEN (V "buf" ==? 0) (
    G "ret_sb_reserve" ::= 2 ;;
    RET) ;;
  CALL "sb_is_view" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
  WHEN (G "ret_sb_is_view" !=? 0) (
    G "ret_sb_reserve" ::= 2 ;;
    RET) ;;
  "needed" ::= BV.add 64 (V "needed") 1 ;;
  ("$a" ::= V "buf" + 24 ;;
   ASSERT (V "buf$b" <=? V "buf" + 24 &&? V "buf" + 24 + 8 <=? V "buf$e") ;;
   "al" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "rem" ::= BV.sub 64 (V "al") (V "dl") ;;
  WHEN (V "needed" <=? V "rem") (
    G "ret_sb_reserve" ::= 0 ;;
    RET) ;;
  CALL "sb_compact" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
  ("$a" ::= V "buf" + 24 ;;
   ASSERT (V "buf$b" <=? V "buf" + 24 &&? V "buf" + 24 + 8 <=? V "buf$e") ;;
   "al" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "rem" ::= BV.sub 64 (V "al") (V "dl") ;;
  WHEN (V "needed" <=? V "rem") (
    G "ret_sb_reserve" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "buf" + 24 ;;
   ASSERT (V "buf$b" <=? V "buf" + 24 &&? V "buf" + 24 + 8 <=? V "buf$e") ;;
   "asz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "asz" ==? 0) ("asz" ::= 16) ;;
  "asz" ::= BV.shl 64 (V "asz") 1 ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "rem" ::= BV.sub 64 (V "asz") (V "dl") ;;
  WHILE (V "rem" <? V "needed") (
    "asz" ::= BV.shl 64 (V "asz") 1 ;;
    ("$a" ::= V "buf" + 8 ;;
     ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
     "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "rem" ::= BV.sub 64 (V "asz") (V "dl")) ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  CALL "wrap_realloc" [V "a" + 0, V "a$b", V "a$e", V "asz"] ;;
  ("p" ::= G "ret_wrap_realloc" + 0 ;;
   "p$b" ::= G "ret_wrap_realloc$b" ;;
   "p$e" ::= G "ret_wrap_realloc$e") ;;
  WHEN (V "p" ==? 0) (
    G "ret_sb_reserve" ::= 15 ;;
    RET) ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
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
  ("$v" ::= V "asz" ;;
   "$a" ::= V "buf" + 24 ;;
   ASSERT (V "buf$b" <=? V "buf" + 24 &&? V "buf" + 24 + 8 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "p" ;;
   "$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 8 <=? V "buf$e") ;;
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
  G "ret_sb_reserve" ::= 0 ;;
  RET

def sb_addBody : Cmd :=
  WHEN (V "data" ==? 0 &&? V "data_n" !=? 0) (
    G "ret_sb_add" ::= 2 ;;
    RET) ;;
  WHEN (V "data_n" ==? 0) (
    G "ret_sb_add" ::= 0 ;;
    RET) ;;
  CALL "sb_reserve" [V "buf" + 0, V "buf$b", V "buf$e", V "data_n"] ;;
  "st" ::= G "ret_sb_reserve" ;;
  WHEN (V "st" !=? 0) (
    G "ret_sb_add" ::= V "st" ;;
    RET) ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  CALL "memcpy" [V "a" + V "dl", V "a$b", V "a$e", V "data" + 0, V "data$b", V "data$e", V "data_n"] ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "dl") (V "data_n") ;;
   "$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_sb_add" ::= 0 ;;
  RET

def sb_add_byteBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("bp" ::= G "ret_alloca" + 0 ;;
    "bp$b" ::= G "ret_alloca$b" ;;
    "bp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "b" ;;
    "$a" ::= V "bp" + 0 ;;
    ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "sb_add" [V "buf" + 0, V "buf$b", V "buf$e", V "bp" + 0, V "bp$b", V "bp$e", 1] ;;
   G "ret_sb_add_byte" ::= G "ret_sb_add" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def sb_takeBody : Cmd :=
  ("p" ::= 0 ;;
   "p$b" ::= 0 ;;
   "p$e" ::= 0) ;;
  ("nul" ::= 0 ;;
   "nul$b" ::= 0 ;;
   "nul$e" ::= 0) ;;
  WHEN (V "buf" ==? 0 ||? V "len" ==? 0) (
    (G "ret_sb_take" ::= V "nul" + 0 ;;
     G "ret_sb_take$b" ::= V "nul$b" ;;
     G "ret_sb_take$e" ::= V "nul$e") ;;
    RET) ;;
  CALL "sb_is_view" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
  WHEN (G "ret_sb_is_view" !=? 0) (
    (G "ret_sb_take" ::= V "nul" + 0 ;;
     G "ret_sb_take$b" ::= V "nul$b" ;;
     G "ret_sb_take$e" ::= V "nul$e") ;;
    RET) ;;
  CALL "sb_compact" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
   "a" ::= A "mem" (V "$a") ;;
   "a$b" ::= A "mbase" (V "$a") ;;
   "a$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "a" ==? 0) (
    CALL "sb_reserve" [V "buf" + 0, V "buf$b", V "buf$e", 1] ;;
    WHEN (G "ret_sb_reserve" !=? 0) (
      (G "ret_sb_take" ::= V "nul" + 0 ;;
       G "ret_sb_take$b" ::= V "nul$b" ;;
       G "ret_sb_take$e" ::= V "nul$e") ;;
      RET)) ;;
  ("$a" ::= V "buf" + 16 ;;
   ASSERT (V "buf$b" <=? V "buf" + 16 &&? V "buf" + 16 + 8 <=? V "buf$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= V "dl" ;;
   "$a" ::= V "len" + 0 ;;
   ASSERT (V "len$b" <=? V "len" + 0 &&? V "len" + 0 + 8 <=? V "len$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  CALL "wrap_free" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
  (G "ret_sb_take" ::= V "p" + 0 ;;
   G "ret_sb_take$b" ::= V "p$b" ;;
   G "ret_sb_take$e" ::= V "p$e") ;;
  RET

def sb_take_cstrBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("n_cell" ::= G "ret_alloca" + 0 ;;
    "n_cell$b" ::= G "ret_alloca$b" ;;
    "n_cell$e" ::= G "ret_alloca$e") ;;
   CALL "sb_take" [V "buf" + 0, V "buf$b", V "buf$e", V "n_cell" + 0, V "n_cell$b", V "n_cell$e"] ;;
   ("p" ::= G "ret_sb_take" + 0 ;;
    "p$b" ::= G "ret_sb_take$b" ;;
    "p$e" ::= G "ret_sb_take$e") ;;
   WHEN (V "p" ==? 0) (
     (G "ret_sb_take_cstr" ::= V "p" + 0 ;;
      G "ret_sb_take_cstr$b" ::= V "p$b" ;;
      G "ret_sb_take_cstr$e" ::= V "p$e") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "len" !=? 0) (
     ("$a" ::= V "n_cell" + 0 ;;
      ASSERT (V "n_cell$b" <=? V "n_cell" + 0 &&? V "n_cell" + 0 + 8 <=? V "n_cell$e") ;;
      "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "$v" ::= V "m" ;;
     "$a" ::= V "len" + 0 ;;
     ASSERT (V "len$b" <=? V "len" + 0 &&? V "len" + 0 + 8 <=? V "len$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
   ("$a" ::= V "n_cell" + 0 ;;
    ASSERT (V "n_cell$b" <=? V "n_cell" + 0 &&? V "n_cell" + 0 + 8 <=? V "n_cell$e") ;;
    "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "p" + V "m" ;;
    ASSERT (V "p$b" <=? V "p" + V "m" &&? V "p" + V "m" + 1 <=? V "p$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   (G "ret_sb_take_cstr" ::= V "p" + 0 ;;
    G "ret_sb_take_cstr$b" ::= V "p$b" ;;
    G "ret_sb_take_cstr$e" ::= V "p$e") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def sb_cursorBody : Cmd :=
  ("nul" ::= 0 ;;
   "nul$b" ::= 0 ;;
   "nul$e" ::= 0) ;;
  WHEN (V "len" !=? 0) (
    "$v" ::= 0 ;;
    "$a" ::= V "len" + 0 ;;
    ASSERT (V "len$b" <=? V "len" + 0 &&? V "len" + 0 + 8 <=? V "len$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  WHEN (V "buf" ==? 0 ||? V "len" ==? 0) (
    (G "ret_sb_cursor" ::= V "nul" + 0 ;;
     G "ret_sb_cursor$b" ::= V "nul$b" ;;
     G "ret_sb_cursor$e" ::= V "nul$e") ;;
    RET) ;;
  ("$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 8 <=? V "buf$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "d" ==? 0) (
    (G "ret_sb_cursor" ::= V "nul" + 0 ;;
     G "ret_sb_cursor$b" ::= V "nul$b" ;;
     G "ret_sb_cursor$e" ::= V "nul$e") ;;
    RET) ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "buf" + 32 ;;
   ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.sub 64 (V "dl") (V "o") ;;
   "$a" ::= V "len" + 0 ;;
   ASSERT (V "len$b" <=? V "len" + 0 &&? V "len" + 0 + 8 <=? V "len$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "len" + 0 ;;
   ASSERT (V "len$b" <=? V "len" + 0 &&? V "len" + 0 + 8 <=? V "len$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "l" ==? 0) (
    (G "ret_sb_cursor" ::= V "nul" + 0 ;;
     G "ret_sb_cursor$b" ::= V "nul$b" ;;
     G "ret_sb_cursor$e" ::= V "nul$e") ;;
    RET) ;;
  ("$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 8 <=? V "buf$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "buf" + 32 ;;
   ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("r" ::= V "d" + V "o" ;;
   "r$b" ::= V "d$b" ;;
   "r$e" ::= V "d$e") ;;
  (G "ret_sb_cursor" ::= V "r" + 0 ;;
   G "ret_sb_cursor$b" ::= V "r$b" ;;
   G "ret_sb_cursor$e" ::= V "r$e") ;;
  RET

def sb_advanceBody : Cmd :=
  CALL "sb_left" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
  "rem" ::= G "ret_sb_left" ;;
  WHEN (V "rem" <? V "len") (
    G "ret_sb_advance" ::= 10 ;;
    RET) ;;
  ("$a" ::= V "buf" + 32 ;;
   ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "o") (V "len") ;;
   "$a" ::= V "buf" + 32 ;;
   ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_sb_advance" ::= 0 ;;
  RET

def sb_read_bytesBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("rl" ::= G "ret_alloca" + 0 ;;
    "rl$b" ::= G "ret_alloca$b" ;;
    "rl$e" ::= G "ret_alloca$e") ;;
   CALL "sb_cursor" [V "buf" + 0, V "buf$b", V "buf$e", V "rl" + 0, V "rl$b", V "rl$e"] ;;
   ("p" ::= G "ret_sb_cursor" + 0 ;;
    "p$b" ::= G "ret_sb_cursor$b" ;;
    "p$e" ::= G "ret_sb_cursor$e") ;;
   WHEN (V "buf" ==? 0 ||? V "bytes" ==? 0 ||? V "len" ==? 0) (
     G "ret_sb_read_bytes" ::= 10 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "rl" + 0 ;;
    ASSERT (V "rl$b" <=? V "rl" + 0 &&? V "rl" + 0 + 8 <=? V "rl$e") ;;
    "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "r" <? V "len") (
     G "ret_sb_read_bytes" ::= 10 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "memcpy" [V "bytes" + 0, V "bytes$b", V "bytes$e", V "p" + 0, V "p$b", V "p$e", V "len"] ;;
   CALL "sb_advance" [V "buf" + 0, V "buf$b", V "buf$e", V "len"] ;;
   G "ret_sb_read_bytes" ::= G "ret_sb_advance" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def sb_leftBody : Cmd :=
  WHEN (V "buf" ==? 0) (
    G "ret_sb_left" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "buf" + 32 ;;
   ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  G "ret_sb_left" ::= BV.sub 64 (V "dl") (V "o") ;;
  RET

def sb_peekBody : Cmd :=
  CALL "sb_cursor" [V "buf" + 0, V "buf$b", V "buf$e", V "len" + 0, V "len$b", V "len$e"] ;;
  (G "ret_sb_peek" ::= G "ret_sb_cursor" + 0 ;;
   G "ret_sb_peek$b" ::= G "ret_sb_cursor$b" ;;
   G "ret_sb_peek$e" ::= G "ret_sb_cursor$e") ;;
  RET

def sb_get_posBody : Cmd :=
  WHEN (V "buf" ==? 0) (
    G "ret_sb_get_pos" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "buf" + 32 ;;
   ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  G "ret_sb_get_pos" ::= V "o" ;;
  RET

def sb_set_posBody : Cmd :=
  WHEN (V "buf" ==? 0) (
    G "ret_sb_set_pos" ::= 2 ;;
    RET) ;;
  ("$a" ::= V "buf" + 8 ;;
   ASSERT (V "buf$b" <=? V "buf" + 8 &&? V "buf" + 8 + 8 <=? V "buf$e") ;;
   "dl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "dl" <? V "idx") (
    G "ret_sb_set_pos" ::= 2 ;;
    RET) ;;
  ("$v" ::= V "idx" ;;
   "$a" ::= V "buf" + 32 ;;
   ASSERT (V "buf$b" <=? V "buf" + 32 &&? V "buf" + 32 + 8 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_sb_set_pos" ::= 0 ;;
  RET

def is_specialBody : Cmd :=
  IF (V "ch" ==? 34 ||? V "ch" ==? 46 ||? V "ch" ==? 59 ||? V "ch" ==? 92 ||? V "ch" ==? 40 ||? V "ch" ==? 41 ||? V "ch" ==? 64 ||? V "ch" ==? 36) (
    G "ret_is_special" ::= 1 ;;
    RET) (
    G "ret_is_special" ::= 0 ;;
    RET)

def copy_labelBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("rl" ::= G "ret_alloca" + 0 ;;
    "rl$b" ::= G "ret_alloca$b" ;;
    "rl$e" ::= G "ret_alloca$e") ;;
   CALL "alloca" [4] ;;
   ("escape" ::= G "ret_alloca" + 0 ;;
    "escape$b" ::= G "ret_alloca$b" ;;
    "escape$e" ::= G "ret_alloca$e") ;;
   CALL "sb_peek" [V "buf" + 0, V "buf$b", V "buf$e", V "rl" + 0, V "rl$b", V "rl$e"] ;;
   ("p" ::= G "ret_sb_peek" + 0 ;;
    "p$b" ::= G "ret_sb_peek$b" ;;
    "p$e" ::= G "ret_sb_peek$e") ;;
   WHEN (V "buf" ==? 0 ||? V "len" ==? 0) (
     G "ret_copy_label" ::= 10 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "rl" + 0 ;;
    ASSERT (V "rl$b" <=? V "rl" + 0 &&? V "rl" + 0 + 8 <=? V "rl$e") ;;
    "r" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "r" <? V "len") (
     G "ret_copy_label" ::= 10 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "len") (
     ("$a" ::= V "p" + V "i" ;;
      ASSERT (V "p$b" <=? V "p" + V "i" &&? V "p" + V "i" + 1 <=? V "p$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "strict" !=? 0 &&? !? (V "c" >=? 97 &&? V "c" <=? 122 ||? V "c" >=? 65 &&? V "c" <=? 90 ||? V "c" >=? 48 &&? V "c" <=? 57 ||? V "c" ==? 45 ||? V "c" ==? 46 ||? V "c" ==? 95 ||? V "c" ==? 47 ||? V "c" ==? 42)) (
       G "ret_copy_label" ::= 10 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     WHEN (V "into" !=? 0) (
       IF (!? (V "c" >=? 32 &&? V "c" <=? 126)) (
         ("$v" ::= 92 ;;
          "$a" ::= V "escape" + 0 ;;
          ASSERT (V "escape$b" <=? V "escape" + 0 &&? V "escape" + 0 + 1 <=? V "escape$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= BV.cast 8 (48 + BV.udiv 32 (V "c") 100) ;;
          "$a" ::= V "escape" + 1 ;;
          ASSERT (V "escape$b" <=? V "escape" + 1 &&? V "escape" + 1 + 1 <=? V "escape$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= BV.cast 8 (48 + BV.udiv 32 (BV.urem 32 (V "c") 100) 10) ;;
          "$a" ::= V "escape" + 2 ;;
          ASSERT (V "escape$b" <=? V "escape" + 2 &&? V "escape" + 2 + 1 <=? V "escape$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= BV.cast 8 (48 + BV.urem 32 (V "c") 10) ;;
          "$a" ::= V "escape" + 3 ;;
          ASSERT (V "escape$b" <=? V "escape" + 3 &&? V "escape" + 3 + 1 <=? V "escape$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         CALL "sb_add" [V "into" + 0, V "into$b", V "into$e", V "escape" + 0, V "escape$b", V "escape$e", 4] ;;
         "st" ::= G "ret_sb_add" ;;
         WHEN (V "st" !=? 0) (
           G "ret_copy_label" ::= V "st" ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) (
         CALL "is_special" [V "c"] ;;
         WHEN (G "ret_is_special" !=? 0) (
           CALL "sb_add_byte" [V "into" + 0, V "into$b", V "into$e", 92] ;;
           "st" ::= G "ret_sb_add_byte" ;;
           WHEN (V "st" !=? 0) (
             G "ret_copy_label" ::= V "st" ;;
             G "stk_top" ::= V "$sp" ;;
             RET)) ;;
         CALL "sb_add_byte" [V "into" + 0, V "into$b", V "into$e", V "c"] ;;
         "st" ::= G "ret_sb_add_byte" ;;
         WHEN (V "st" !=? 0) (
           G "ret_copy_label" ::= V "st" ;;
           G "stk_top" ::= V "$sp" ;;
           RET))) ;;
     "i" ::= BV.add 64 (V "i") 1) ;;
   CALL "sb_advance" [V "buf" + 0, V "buf$b", V "buf$e", V "len"] ;;
   G "ret_copy_label" ::= G "ret_sb_advance" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def read_nameBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("resume_at" ::= 0 ;;
   ("out_sb" ::= 0 ;;
    "out_sb$b" ::= 0 ;;
    "out_sb$e" ::= 0) ;;
   CALL "alloca" [1] ;;
   ("cp" ::= G "ret_alloca" + 0 ;;
    "cp$b" ::= G "ret_alloca$b" ;;
    "cp$e" ::= G "ret_alloca$e") ;;
   CALL "sb_get_pos" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
   "seg_start" ::= G "ret_sb_get_pos" ;;
   WHEN (V "buf" ==? 0) (
     G "ret_read_name" ::= 2 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "name" !=? 0) (
     CALL "sb_open" [] ;;
     ("out_sb" ::= G "ret_sb_open" + 0 ;;
      "out_sb$b" ::= G "ret_sb_open$b" ;;
      "out_sb$e" ::= G "ret_sb_open$e") ;;
     WHEN (V "out_sb" ==? 0) (
       "st" ::= 15 ;;
       WHEN (V "st" ==? 10) ("st" ::= 8) ;;
       CALL "sb_drop" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
       G "ret_read_name" ::= V "st" ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     CALL "sb_get_pos" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
     WHEN (G "ret_sb_get_pos" <? V "seg_start") (
       CALL "sb_get_pos" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
       "seg_start" ::= G "ret_sb_get_pos") ;;
     CALL "sb_read_bytes" [V "buf" + 0, V "buf$b", V "buf$e", V "cp" + 0, V "cp$b", V "cp$e", 1] ;;
     "st" ::= G "ret_sb_read_bytes" ;;
     WHEN (V "st" !=? 0) (
       WHEN (V "st" ==? 10) ("st" ::= 8) ;;
       CALL "sb_drop" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
       G "ret_read_name" ::= V "st" ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "cp" + 0 ;;
      ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
      "cv" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (BV.band 32 (V "cv") 192 ==? 192) (
       ("$a" ::= V "cp" + 0 ;;
        ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
        "cv" ::= A "mem" (V "$a") + 256 * 0) ;;
       "offset" ::= BV.shl 32 (BV.band 32 (V "cv") 63) 8 ;;
       CALL "sb_read_bytes" [V "buf" + 0, V "buf$b", V "buf$e", V "cp" + 0, V "cp$b", V "cp$e", 1] ;;
       "st" ::= G "ret_sb_read_bytes" ;;
       WHEN (V "st" !=? 0) (
         WHEN (V "st" ==? 10) ("st" ::= 8) ;;
         CALL "sb_drop" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
         G "ret_read_name" ::= V "st" ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       ("$a" ::= V "cp" + 0 ;;
        ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
        "cv" ::= A "mem" (V "$a") + 256 * 0) ;;
       "offset" ::= BV.bor 64 (V "offset") (V "cv") ;;
       WHEN (V "seg_start" <=? V "offset") (
         "st" ::= 8 ;;
         WHEN (V "st" ==? 10) ("st" ::= 8) ;;
         CALL "sb_drop" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
         G "ret_read_name" ::= V "st" ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       WHEN (V "resume_at" ==? 0) (
         CALL "sb_get_pos" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
         "resume_at" ::= G "ret_sb_get_pos") ;;
       CALL "sb_set_pos" [V "buf" + 0, V "buf$b", V "buf$e", V "offset"] ;;
       "st" ::= G "ret_sb_set_pos" ;;
       WHEN (V "st" !=? 0) (
         "st" ::= 8 ;;
         WHEN (V "st" ==? 10) ("st" ::= 8) ;;
         CALL "sb_drop" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
         G "ret_read_name" ::= V "st" ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) (
       ("$a" ::= V "cp" + 0 ;;
        ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
        "cv" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (BV.band 32 (V "cv") 192 !=? 0) (
         "st" ::= 8 ;;
         WHEN (V "st" ==? 10) ("st" ::= 8) ;;
         CALL "sb_drop" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
         G "ret_read_name" ::= V "st" ;;
         G "stk_top" ::= V "$sp" ;;
         RET) (
         ("$a" ::= V "cp" + 0 ;;
          ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
          "cv" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "cv" ==? 0) (
           "go" ::= 0) (
           CALL "sb_left" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
           WHEN (G "ret_sb_left" !=? 0 &&? V "name" !=? 0) (
             CALL "sb_add_byte" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e", 46] ;;
             "st" ::= G "ret_sb_add_byte" ;;
             WHEN (V "st" !=? 0) (
               WHEN (V "st" ==? 10) ("st" ::= 8) ;;
               CALL "sb_drop" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
               G "ret_read_name" ::= V "st" ;;
               G "stk_top" ::= V "$sp" ;;
               RET)) ;;
           ("$a" ::= V "cp" + 0 ;;
            ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
            "cv" ::= A "mem" (V "$a") + 256 * 0) ;;
           CALL "copy_label" [V "buf" + 0, V "buf$b", V "buf$e", V "out_sb" + 0, V "out_sb$b", V "out_sb$e", V "cv", V "strict"] ;;
           "st" ::= G "ret_copy_label" ;;
           WHEN (V "st" !=? 0) (
             WHEN (V "st" ==? 10) ("st" ::= 8) ;;
             CALL "sb_drop" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
             G "ret_read_name" ::= V "st" ;;
             G "stk_top" ::= V "$sp" ;;
             RET))))) ;;
   WHEN (V "resume_at" !=? 0) (
     CALL "sb_set_pos" [V "buf" + 0, V "buf$b", V "buf$e", V "resume_at"]) ;;
   WHEN (V "name" !=? 0) (
     CALL "sb_take_cstr" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e", 0, 0, 0] ;;
     ("$v" ::= G "ret_sb_take_cstr" ;;
      "$a" ::= V "name" + 0 ;;
      ASSERT (V "name$b" <=? V "name" + 0 &&? V "name" + 0 + 8 <=? V "name$e") ;;
      "mbase"⟦V "$a"⟧ ::= G "ret_sb_take_cstr$b" ;;
      "mend"⟦V "$a"⟧ ::= G "ret_sb_take_cstr$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     ("$a" ::= V "name" + 0 ;;
      ASSERT (V "name$b" <=? V "name" + 0 &&? V "name" + 0 + 8 <=? V "name$e") ;;
      "s" ::= A "mem" (V "$a") ;;
      "s$b" ::= A "mbase" (V "$a") ;;
      "s$e" ::= A "mend" (V "$a")) ;;
     WHEN (V "s" ==? 0) (
       "st" ::= 15 ;;
       WHEN (V "st" ==? 10) ("st" ::= 8) ;;
       CALL "sb_drop" [V "out_sb" + 0, V "out_sb$b", V "out_sb$e"] ;;
       G "ret_read_name" ::= V "st" ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   G "ret_read_name" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- A reader of a sequence of length-prefixed labels with backward references
(`readName`), called by `harness` with
`strict = 1`: every label byte must satisfy `isNameChar`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_sb_is_view" : GVar), ("ret_sb_reserve" : GVar), ("ret_sb_add" : GVar), ("ret_sb_add_byte" : GVar), ("ret_sb_advance" : GVar), ("ret_sb_read_bytes" : GVar), ("ret_sb_left" : GVar), ("ret_sb_get_pos" : GVar), ("ret_sb_set_pos" : GVar), ("ret_is_special" : GVar), ("ret_copy_label" : GVar), ("ret_read_name" : GVar), ("h_stage" : GVar), ("ret_inner_alloc" : GVar), ("ret_inner_alloc$b" : GVar), ("ret_inner_alloc$e" : GVar), ("ret_inner_realloc" : GVar), ("ret_inner_realloc$b" : GVar), ("ret_inner_realloc$e" : GVar), ("ret_wrap_alloc" : GVar), ("ret_wrap_alloc$b" : GVar), ("ret_wrap_alloc$e" : GVar), ("ret_wrap_realloc" : GVar), ("ret_wrap_realloc$b" : GVar), ("ret_wrap_realloc$e" : GVar), ("ret_wrap_alloc_zero" : GVar), ("ret_wrap_alloc_zero$b" : GVar), ("ret_wrap_alloc_zero$e" : GVar), ("ret_sb_open" : GVar), ("ret_sb_open$b" : GVar), ("ret_sb_open$e" : GVar), ("ret_sb_open_view" : GVar), ("ret_sb_open_view$b" : GVar), ("ret_sb_open_view$e" : GVar), ("ret_sb_take" : GVar), ("ret_sb_take$b" : GVar), ("ret_sb_take$e" : GVar), ("ret_sb_take_cstr" : GVar), ("ret_sb_take_cstr$b" : GVar), ("ret_sb_take_cstr$e" : GVar), ("ret_sb_cursor" : GVar), ("ret_sb_cursor$b" : GVar), ("ret_sb_cursor$e" : GVar), ("ret_sb_peek" : GVar), ("ret_sb_peek$b" : GVar), ("ret_sb_peek$e" : GVar), ("h_buf" : GVar), ("h_buf$b" : GVar), ("h_buf$e" : GVar), ("h_name" : GVar), ("h_name$b" : GVar), ("h_name$e" : GVar)]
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
    (("main", proc [] ["nul", "nul$b", "nul$e", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("inner_alloc", proc ["size"] ["nul", "nul$b", "nul$e", "$a", "$v"] inner_allocBody) : PName × Proc),
    (("inner_realloc", proc ["p", "p$b", "p$e", "size"] ["$a", "$v"] inner_reallocBody) : PName × Proc),
    (("wrap_alloc", proc ["size"] ["$a", "$v"] wrap_allocBody) : PName × Proc),
    (("wrap_realloc", proc ["ptr", "ptr$b", "ptr$e", "size"] ["$a", "$v"] wrap_reallocBody) : PName × Proc),
    (("wrap_free", proc ["ptr", "ptr$b", "ptr$e"] ["$a", "$v"] wrap_freeBody) : PName × Proc),
    (("wrap_alloc_zero", proc ["size"] ["p", "p$b", "p$e", "$a", "$v"] wrap_alloc_zeroBody) : PName × Proc),
    (("sb_open", proc [] ["buf", "buf$b", "buf$e", "$a", "$v"] sb_openBody) : PName × Proc),
    (("sb_open_view", proc ["data", "data$b", "data$e", "data_n"] ["buf", "buf$b", "buf$e", "nul", "nul$b", "nul$e", "$a", "$v"] sb_open_viewBody) : PName × Proc),
    (("sb_drop", proc ["buf", "buf$b", "buf$e"] ["a", "a$b", "a$e", "$a", "$v"] sb_dropBody) : PName × Proc),
    (("sb_is_view", proc ["buf", "buf$b", "buf$e"] ["d", "d$b", "d$e", "a", "a$b", "a$e", "$a", "$v"] sb_is_viewBody) : PName × Proc),
    (("sb_compact", proc ["buf", "buf$b", "buf$e"] ["a", "a$b", "a$e", "a2", "a2$b", "a2$e", "prefix", "dsize", "t", "o", "l", "$a", "$v"] sb_compactBody) : PName × Proc),
    (("sb_reserve", proc ["buf", "buf$b", "buf$e", "needed"] ["p", "p$b", "p$e", "a", "a$b", "a$e", "rem", "asz", "al", "dl", "$a", "$v"] sb_reserveBody) : PName × Proc),
    (("sb_add", proc ["buf", "buf$b", "buf$e", "data", "data$b", "data$e", "data_n"] ["a", "a$b", "a$e", "dl", "st", "$a", "$v"] sb_addBody) : PName × Proc),
    (("sb_add_byte", proc ["buf", "buf$b", "buf$e", "b"] ["bp", "bp$b", "bp$e", "$a", "$v", "$sp"] sb_add_byteBody) : PName × Proc),
    (("sb_take", proc ["buf", "buf$b", "buf$e", "len", "len$b", "len$e"] ["p", "p$b", "p$e", "nul", "nul$b", "nul$e", "a", "a$b", "a$e", "dl", "$a", "$v"] sb_takeBody) : PName × Proc),
    (("sb_take_cstr", proc ["buf", "buf$b", "buf$e", "len", "len$b", "len$e"] ["p", "p$b", "p$e", "n_cell", "n_cell$b", "n_cell$e", "m", "$a", "$v", "$sp"] sb_take_cstrBody) : PName × Proc),
    (("sb_cursor", proc ["buf", "buf$b", "buf$e", "len", "len$b", "len$e"] ["nul", "nul$b", "nul$e", "d", "d$b", "d$e", "r", "r$b", "r$e", "dl", "o", "l", "$a", "$v"] sb_cursorBody) : PName × Proc),
    (("sb_advance", proc ["buf", "buf$b", "buf$e", "len"] ["rem", "o", "$a", "$v"] sb_advanceBody) : PName × Proc),
    (("sb_read_bytes", proc ["buf", "buf$b", "buf$e", "bytes", "bytes$b", "bytes$e", "len"] ["p", "p$b", "p$e", "rl", "rl$b", "rl$e", "r", "$a", "$v", "$sp"] sb_read_bytesBody) : PName × Proc),
    (("sb_left", proc ["buf", "buf$b", "buf$e"] ["dl", "o", "$a", "$v"] sb_leftBody) : PName × Proc),
    (("sb_peek", proc ["buf", "buf$b", "buf$e", "len", "len$b", "len$e"] ["$a", "$v"] sb_peekBody) : PName × Proc),
    (("sb_get_pos", proc ["buf", "buf$b", "buf$e"] ["o", "$a", "$v"] sb_get_posBody) : PName × Proc),
    (("sb_set_pos", proc ["buf", "buf$b", "buf$e", "idx"] ["dl", "$a", "$v"] sb_set_posBody) : PName × Proc),
    (("is_special", proc ["ch"] ["$a", "$v"] is_specialBody) : PName × Proc),
    (("copy_label", proc ["buf", "buf$b", "buf$e", "into", "into$b", "into$e", "len", "strict"] ["p", "p$b", "p$e", "rl", "rl$b", "rl$e", "escape", "escape$b", "escape$e", "r", "i", "c", "st", "$a", "$v", "$sp"] copy_labelBody) : PName × Proc),
    (("read_name", proc ["buf", "buf$b", "buf$e", "name", "name$b", "name$e", "strict"] [("out_sb" : Var), ("out_sb$b" : Var), ("out_sb$e" : Var), ("cp" : Var), ("cp$b" : Var), ("cp$e" : Var), ("s" : Var), ("s$b" : Var), ("s$e" : Var), ("resume_at" : Var), ("seg_start" : Var), ("st" : Var), ("cv" : Var), ("offset" : Var), ("go" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] read_nameBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T001
