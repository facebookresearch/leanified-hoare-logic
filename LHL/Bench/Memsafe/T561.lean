/-
  memsafe benchmark `memsafe_561`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T561Wf.lean`.

  SPDX-License-Identifier: Apache-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T561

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
  (CALL "galloc" [5] ;;
   (G "tag_text" ::= G "ret_galloc" + 0 ;;
    G "tag_text$b" ::= G "ret_galloc$b" ;;
    G "tag_text$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 66 ;;
    "$a" ::= G "tag_text" + 0 ;;
    ASSERT (G "tag_text$b" <=? G "tag_text" + 0 &&? G "tag_text" + 0 + 1 <=? G "tag_text$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 70 ;;
    "$a" ::= G "tag_text" + 1 ;;
    ASSERT (G "tag_text$b" <=? G "tag_text" + 1 &&? G "tag_text" + 1 + 1 <=? G "tag_text$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 66 ;;
    "$a" ::= G "tag_text" + 2 ;;
    ASSERT (G "tag_text$b" <=? G "tag_text" + 2 &&? G "tag_text" + 2 + 1 <=? G "tag_text$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   "$v" ::= 83 ;;
   "$a" ::= G "tag_text" + 3 ;;
   ASSERT (G "tag_text$b" <=? G "tag_text" + 3 &&? G "tag_text" + 3 + 1 <=? G "tag_text$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "h_nomem" ::= 0 ;;
  G "h_r" ::= 0 ;;
  CALL "malloc" [G "$n"] ;;
  (G "h_buf" ::= G "ret_malloc" + 0 ;;
   G "h_buf$b" ::= G "ret_malloc$b" ;;
   G "h_buf$e" ::= G "ret_malloc$e") ;;
  IF (G "h_buf" ==? 0) (
    G "h_nomem" ::= 1) (
    CALL "memcpy" [G "h_buf" + 0, G "h_buf$b", G "h_buf$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
    CALL "kind_top_sized" [G "h_buf" + 0, G "h_buf$b", G "h_buf$e", G "$n"] ;;
    G "h_r" ::= G "ret_kind_top_sized")

def kind_top_sizedBody : Cmd :=
  CALL "blob_top_sized" [V "img" + 0, V "img$b", V "img$e", V "img_len", G "tag_text" + 0, G "tag_text$b", G "tag_text$e", 1] ;;
  G "ret_kind_top_sized" ::= G "ret_blob_top_sized" ;;
  RET

def blob_top_sizedBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("lp" ::= G "ret_alloca" + 0 ;;
    "lp$b" ::= G "ret_alloca$b" ;;
    "lp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "img_len" ;;
    "$a" ::= V "lp" + 0 ;;
    ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   (CALL "blob_head_sized" [V "img" + 0, V "img$b", V "img$e", V "lp" + 0, V "lp$b", V "lp$e", V "want" + 0, V "want$b", V "want$e"] ;;
    WHEN (G "ret_blob_head_sized" !=? 0) (
      CALL "blob_head_sized" [V "img" + 0, V "img$b", V "img$e", V "lp" + 0, V "lp$b", V "lp$e", V "want" + 0, V "want$b", V "want$e"] ;;
      G "ret_blob_top_sized" ::= G "ret_blob_head_sized" ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "lp" + 0 ;;
    ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
    "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "img" + 4 ;;
    ASSERT (V "img$b" <=? V "img" + 4 &&? V "img" + 4 + 4 <=? V "img$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   CALL "rec_ok" [V "img" + 0, V "img$b", V "img$e", BV.cast 32 (V "s"), 4, V "x", 100, V "tag"] ;;
   G "ret_blob_top_sized" ::= G "ret_rec_ok" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def blob_head_sizedBody : Cmd :=
  WHEN (BV.band 64 (V "img") 3 !=? 0) (
    G "ret_blob_head_sized" ::= 5 ;;
    RET) ;;
  ("$a" ::= V "len_cell" + 0 ;;
   ASSERT (V "len_cell$b" <=? V "len_cell" + 0 &&? V "len_cell" + 0 + 8 <=? V "len_cell$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "s" >? 4294967287) (
    G "ret_blob_head_sized" ::= 6 ;;
    RET) ;;
  ("$a" ::= V "len_cell" + 0 ;;
   ASSERT (V "len_cell$b" <=? V "len_cell" + 0 &&? V "len_cell" + 0 + 8 <=? V "len_cell$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "s" <? 12) (
    G "ret_blob_head_sized" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "img" + 0 ;;
   ASSERT (V "img$b" <=? V "img" + 0 &&? V "img" + 0 + 4 <=? V "img$e") ;;
   "lf" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$a" ::= V "len_cell" + 0 ;;
   ASSERT (V "len_cell$b" <=? V "len_cell" + 0 &&? V "len_cell" + 0 + 8 <=? V "len_cell$e") ;;
   "s" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (BV.sub 64 (V "s") 4 <? V "lf") (
    G "ret_blob_head_sized" ::= 36 ;;
    RET) ;;
  WHEN (V "want" !=? 0) (
    CALL "tag_of_text" [V "want" + 0, V "want$b", V "want$e"] ;;
    "h2" ::= G "ret_tag_of_text" ;;
    ("$a" ::= V "img" + 8 ;;
     ASSERT (V "img$b" <=? V "img" + 8 &&? V "img" + 8 + 4 <=? V "img$e") ;;
     "h1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (!? (V "h2" ==? 0 ||? V "h1" ==? V "h2")) (
      G "ret_blob_head_sized" ::= 2 ;;
      RET)) ;;
  ("$v" ::= BV.add 64 (V "lf") 4 ;;
   "$a" ::= V "len_cell" + 0 ;;
   ASSERT (V "len_cell$b" <=? V "len_cell" + 0 &&? V "len_cell" + 0 + 8 <=? V "len_cell$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_blob_head_sized" ::= 0 ;;
  RET

def rec_callBody : Cmd :=
  CALL "kind_rec" [V "d" + 0, V "d$b", V "d$e"] ;;
  G "ret_rec_call" ::= G "ret_kind_rec" ;;
  RET

def kind_recBody : Cmd :=
  (CALL "in_scalar" [V "d" + 0, V "d$b", V "d$e", 0, 1, 1] ;;
   "e" ::= G "ret_in_scalar" ;;
   WHEN (V "e" !=? 0) (
     G "ret_kind_rec" ::= V "e" ;;
     RET)) ;;
  (CALL "in_scalar" [V "d" + 0, V "d$b", V "d$e", 1, 1, 1] ;;
   "e" ::= G "ret_in_scalar" ;;
   WHEN (V "e" !=? 0) (
     G "ret_kind_rec" ::= V "e" ;;
     RET)) ;;
  (CALL "in_scalar" [V "d" + 0, V "d$b", V "d$e", 2, 4, 4] ;;
   "e" ::= G "ret_in_scalar" ;;
   WHEN (V "e" !=? 0) (
     G "ret_kind_rec" ::= V "e" ;;
     RET)) ;;
  (CALL "in_scalar" [V "d" + 0, V "d$b", V "d$e", 3, 2, 2] ;;
   "e" ::= G "ret_in_scalar" ;;
   WHEN (V "e" !=? 0) (
     G "ret_kind_rec" ::= V "e" ;;
     RET)) ;;
  G "ret_kind_rec" ::= 0 ;;
  RET

def ref_fitsBody : Cmd :=
  "k" ::= BV.add 32 (V "at") (V "rel") ;;
  WHEN (4 <=? 2 &&? V "k" + 4 <? V "k") (
    G "ret_ref_fits" ::= 0 ;;
    RET) ;;
  IF (V "at" <? V "k" &&? V "k" + 4 <=? V "img_end" &&? BV.band 32 (V "k") 3 ==? 0) (
    G "ret_ref_fits" ::= 1 ;;
    RET) (
    G "ret_ref_fits" ::= 0 ;;
    RET)

def slot_ofBody : Cmd :=
  "vo" ::= BV.cast 16 ((V "slot" + 2) * 2) ;;
  ("$a" ::= V "d" + 30 ;;
   ASSERT (V "d$b" <=? V "d" + 30 &&? V "d" + 30 + 2 <=? V "d$e") ;;
   "sz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (V "sz" <=? V "vo") (
    G "ret_slot_of" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "d" + 16 ;;
   ASSERT (V "d$b" <=? V "d" + 16 &&? V "d" + 16 + 8 <=? V "d$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "p" + V "vo" ;;
   ASSERT (V "p$b" <=? V "p" + V "vo" &&? V "p" + V "vo" + 2 <=? V "p$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  G "ret_slot_of" ::= V "x" ;;
  RET

def rec_okBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [32] ;;
   ("d" ::= G "ret_alloca" + 0 ;;
    "d$b" ::= G "ret_alloca$b" ;;
    "d$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "depth" - 1 ;;
    "$a" ::= V "d" + 12 ;;
    ASSERT (V "d$b" <=? V "d" + 12 &&? V "d" + 12 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   WHEN (!? (V "depth" - 1 !=? 0)) (
     G "ret_rec_ok" ::= 3 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "ref_fits" [V "img_end", V "at", V "rel"] ;;
   WHEN (!? (G "ret_ref_fits" !=? 0)) (
     G "ret_rec_ok" ::= 15 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= BV.add 32 (V "at") (V "rel") ;;
    "$a" ::= V "d" + 24 ;;
    ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$a" ::= V "d" + 24 ;;
    ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 4 <=? V "d$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$a" ::= V "d" + 24 ;;
    ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 4 <=? V "d$e") ;;
    "t2" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$a" ::= V "img" + V "t2" ;;
    ASSERT (V "img$b" <=? V "img" + V "t2" &&? V "img" + V "t2" + 4 <=? V "img$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   "dir" ::= BV.sub 32 (V "t") (V "x") ;;
   WHEN (!? (V "dir" <? 2147483648 &&? BV.band 64 (V "dir") 1 ==? 0)) (
     G "ret_rec_ok" ::= 29 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "img_end" <? V "dir" + 2) (
     G "ret_rec_ok" ::= 27 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "img" + V "dir" ;;
    ASSERT (V "img$b" <=? V "img" + V "dir" &&? V "img" + V "dir" + 2 <=? V "img$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   ("$v" ::= V "v" ;;
    "$a" ::= V "d" + 30 ;;
    ASSERT (V "d$b" <=? V "d" + 30 &&? V "d" + 30 + 2 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$a" ::= V "d" + 30 ;;
    ASSERT (V "d$b" <=? V "d" + 30 &&? V "d" + 30 + 2 <=? V "d$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   "dir_end" ::= BV.add 32 (V "dir") (V "v") ;;
   IF (V "dir_end" <=? V "img_end") (
     ("$a" ::= V "d" + 30 ;;
      ASSERT (V "d$b" <=? V "d" + 30 &&? V "d" + 30 + 2 <=? V "d$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     IF (BV.band 64 (V "v") 1 ==? 0) ("c" ::= 1) ("c" ::= 0)) (
     "c" ::= 0) ;;
   WHEN (!? (V "c" !=? 0)) (
     G "ret_rec_ok" ::= 30 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (!? (2 <? 4 ||? V "dir" <=? V "dir_end")) (
     G "ret_rec_ok" ::= 31 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "d" + 30 ;;
    ASSERT (V "d$b" <=? V "d" + 30 &&? V "d" + 30 + 2 <=? V "d$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   WHEN (V "v" <? 4) (
     G "ret_rec_ok" ::= 28 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "img" + BV.cast 32 (V "dir" + 2) ;;
    ASSERT (V "img$b" <=? V "img" + BV.cast 32 (V "dir" + 2) &&? V "img" + BV.cast 32 (V "dir" + 2) + 2 <=? V "img$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   ("$v" ::= V "v" ;;
    "$a" ::= V "d" + 28 ;;
    ASSERT (V "d$b" <=? V "d" + 28 &&? V "d" + 28 + 2 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("$a" ::= V "d" + 24 ;;
    ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 4 <=? V "d$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$a" ::= V "d" + 28 ;;
    ASSERT (V "d$b" <=? V "d" + 28 &&? V "d" + 28 + 2 <=? V "d$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   WHEN (BV.sub 32 (V "img_end") (V "t") <? V "v") (
     G "ret_rec_ok" ::= 20 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("q" ::= V "img" + V "dir" ;;
    "q$b" ::= V "img$b" ;;
    "q$e" ::= V "img$e") ;;
   ("$v" ::= V "q" ;;
    "$a" ::= V "d" + 16 ;;
    ASSERT (V "d$b" <=? V "d" + 16 &&? V "d" + 16 + 8 <=? V "d$e") ;;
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
   ("$v" ::= V "img" ;;
    "$a" ::= V "d" + 0 ;;
    ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "img$b" ;;
    "mend"⟦V "$a"⟧ ::= V "img$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$v" ::= V "img_end" ;;
    "$a" ::= V "d" + 8 ;;
    ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 4 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "rec_call" [V "tag", V "d" + 0, V "d$b", V "d$e"] ;;
   G "ret_rec_ok" ::= G "ret_rec_call" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def tag_of_textBody : Cmd :=
  "h" ::= 0 ;;
  ((("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" ==? 0) (
      G "ret_tag_of_text" ::= V "h" ;;
      RET)) ;;
   ("$a" ::= V "s" + 0 ;;
    ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   "h" ::= BV.add 32 (V "h") (BV.shl 32 (V "c") 0)) ;;
  ((("$a" ::= V "s" + 1 ;;
     ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" ==? 0) (
      G "ret_tag_of_text" ::= V "h" ;;
      RET)) ;;
   ("$a" ::= V "s" + 1 ;;
    ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   "h" ::= BV.add 32 (V "h") (BV.shl 32 (V "c") 8)) ;;
  ((("$a" ::= V "s" + 2 ;;
     ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" ==? 0) (
      G "ret_tag_of_text" ::= V "h" ;;
      RET)) ;;
   ("$a" ::= V "s" + 2 ;;
    ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   "h" ::= BV.add 32 (V "h") (BV.shl 32 (V "c") 16)) ;;
  (SKIP ;;
   ("$a" ::= V "s" + 3 ;;
    ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   "h" ::= BV.add 32 (V "h") (BV.shl 32 (V "c") 24)) ;;
  G "ret_tag_of_text" ::= V "h" ;;
  RET

def scalar_okBody : Cmd :=
  ("$a" ::= V "d" + 0 ;;
   ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
   "p" ::= A "mem" (V "$a") ;;
   "p$b" ::= A "mbase" (V "$a") ;;
   "p$e" ::= A "mend" (V "$a")) ;;
  "at" ::= BV.cast 32 (V "p") ;;
  CALL "slot_of" [V "d" + 0, V "d$b", V "d$e", V "slot"] ;;
  "vte" ::= G "ret_slot_of" ;;
  WHEN (V "vte" ==? 0) (
    WHEN (V "needed" !=? 0) (
      G "ret_scalar_ok" ::= 4 ;;
      RET) ;;
    G "ret_scalar_ok" ::= 0 ;;
    RET) ;;
  "k" ::= V "vte" ;;
  "k2" ::= BV.add 32 (V "k") (V "width") ;;
  ("$a" ::= V "d" + 28 ;;
   ASSERT (V "d$b" <=? V "d" + 28 &&? V "d" + 28 + 2 <=? V "d$e") ;;
   "sp" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  WHEN (V "sp" <? V "k2") (
    G "ret_scalar_ok" ::= 13 ;;
    RET) ;;
  WHEN (!? (2 <? 4 ||? V "k" <=? V "k2")) (
    G "ret_scalar_ok" ::= 14 ;;
    RET) ;;
  ("$a" ::= V "d" + 24 ;;
   ASSERT (V "d$b" <=? V "d" + 24 &&? V "d" + 24 + 4 <=? V "d$e") ;;
   "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "k" ::= BV.add 32 (V "k") (BV.add 32 (V "t") (V "at")) ;;
  WHEN (BV.band 32 (V "k") (BV.sub 32 (V "algn") 1) !=? 0) (
    G "ret_scalar_ok" ::= 12 ;;
    RET) ;;
  G "ret_scalar_ok" ::= 0 ;;
  RET

def in_scalarBody : Cmd :=
  (CALL "scalar_ok" [V "d" + 0, V "d$b", V "d$e", V "slot", 0, V "width", V "algn"] ;;
   WHEN (G "ret_scalar_ok" !=? 0) (
     CALL "scalar_ok" [V "d" + 0, V "d$b", V "d$e", V "slot", 0, V "width", V "algn"] ;;
     G "ret_in_scalar" ::= G "ret_scalar_ok" ;;
     RET)) ;;
  G "ret_in_scalar" ::= 0 ;;
  RET

/-- The root check of a serialised byte image in its sized form (a length field
first), whose root record has four optional scalar members
(`kindRec`): the header and length field, the root
reference, the record's directory, then each member's position, size and
alignment. The harness (`harness`) copies the input into a
fresh buffer of its size. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_r" : GVar), ("h_nomem" : GVar), ("h_buf" : GVar), ("h_buf$b" : GVar), ("h_buf$e" : GVar), ("tag_text" : GVar), ("tag_text$b" : GVar), ("tag_text$e" : GVar), ("ret_ref_fits" : GVar), ("ret_slot_of" : GVar), ("ret_scalar_ok" : GVar), ("ret_ref_slot" : GVar), ("ret_text_ok" : GVar), ("ret_seq_ok" : GVar), ("ret_text_seq_ok" : GVar), ("ret_rec_ok" : GVar), ("ret_rec_seq_ok" : GVar), ("ret_in_scalar" : GVar), ("ret_in_text" : GVar), ("ret_in_text_seq" : GVar), ("ret_in_rec" : GVar), ("ret_in_rec_seq" : GVar), ("ret_tag_of_text" : GVar), ("ret_blob_head" : GVar), ("ret_blob_head_sized" : GVar), ("ret_blob_top" : GVar), ("ret_blob_top_sized" : GVar), ("ret_rec_call" : GVar), ("ret_kind_rec" : GVar), ("ret_pair_rec" : GVar), ("ret_entry_rec" : GVar), ("ret_kind_top" : GVar), ("ret_kind_top_sized" : GVar), ("ret_pair_top" : GVar), ("ret_entry_top" : GVar)]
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
    (("kind_top_sized", proc ["img", "img$b", "img$e", "img_len"] ["$a", "$v"] kind_top_sizedBody) : PName × Proc),
    (("blob_top_sized", proc ["img", "img$b", "img$e", "img_len", "want", "want$b", "want$e", "tag"] ["x", "s", "lp", "lp$b", "lp$e", "$a", "$v", "$sp"] blob_top_sizedBody) : PName × Proc),
    (("blob_head_sized", proc ["img", "img$b", "img$e", "len_cell", "len_cell$b", "len_cell$e", "want", "want$b", "want$e"] ["h1", "h2", "s", "lf", "$a", "$v"] blob_head_sizedBody) : PName × Proc),
    (("rec_call", proc ["tag", "d", "d$b", "d$e"] ["$a", "$v"] rec_callBody) : PName × Proc),
    (("kind_rec", proc ["d", "d$b", "d$e"] ["e", "$a", "$v"] kind_recBody) : PName × Proc),
    (("ref_fits", proc ["img_end", "at", "rel"] ["k", "$a", "$v"] ref_fitsBody) : PName × Proc),
    (("slot_of", proc ["d", "d$b", "d$e", "slot"] ["vo", "sz", "x", "p", "p$b", "p$e", "$a", "$v"] slot_ofBody) : PName × Proc),
    (("rec_ok", proc ["img", "img$b", "img$e", "img_end", "at", "rel", "depth", "tag"] ["t", "t2", "x", "dir", "dir_end", "v", "c", "d", "d$b", "d$e", "q", "q$b", "q$e", "$a", "$v", "$sp"] rec_okBody) : PName × Proc),
    (("tag_of_text", proc ["s", "s$b", "s$e"] ["h", "c", "$a", "$v"] tag_of_textBody) : PName × Proc),
    (("scalar_ok", proc ["d", "d$b", "d$e", "slot", "needed", "width", "algn"] ["at", "vte", "k", "k2", "sp", "t", "p", "p$b", "p$e", "$a", "$v"] scalar_okBody) : PName × Proc),
    (("in_scalar", proc ["d", "d$b", "d$e", "slot", "width", "algn"] ["$a", "$v"] in_scalarBody) : PName × Proc)]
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
  1 + 24 * σ.gv "$n" + 4096 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T561
