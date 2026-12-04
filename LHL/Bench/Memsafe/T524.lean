/-
  memsafe benchmark `memsafe_524`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T524Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T524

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
  (CALL "malloc" [8] ;;
   (G "h_rec" ::= G "ret_malloc" + 0 ;;
    G "h_rec$b" ::= G "ret_malloc$b" ;;
    G "h_rec$e" ::= G "ret_malloc$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "h_rec" + 0 ;;
    ASSERT (G "h_rec$b" <=? G "h_rec" + 0 &&? G "h_rec" + 0 + 4 <=? G "h_rec$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   "$v" ::= 0 ;;
   "$a" ::= G "h_rec" + 4 ;;
   ASSERT (G "h_rec$b" <=? G "h_rec" + 4 &&? G "h_rec" + 4 + 4 <=? G "h_rec$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  CALL "parse_text_n" [G "$in" + 0, G "$in$b", G "$in$e", G "$n", G "h_rec" + 0, G "h_rec$b", G "h_rec$e"] ;;
  G "h_r" ::= G "ret_parse_text_n"

def parse_linesBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("cap" ::= 5 ;;
   (CALL "alloca" [50] ;;
    ("group" ::= G "ret_alloca" + 0 ;;
     "group$b" ::= G "ret_alloca$b" ;;
     "group$e" ::= G "ret_alloca$e") ;;
    CALL "memset" [V "group" + 0, V "group$b", V "group$e", 0, 50] ;;
    CALL "alloca" [50] ;;
    ("last" ::= G "ret_alloca" + 0 ;;
     "last$b" ::= G "ret_alloca$b" ;;
     "last$e" ::= G "ret_alloca$e") ;;
    CALL "memset" [V "last" + 0, V "last$b", V "last$e", 0, 50] ;;
    "row" ::= 0 ;;
    "err" ::= 0 ;;
    CALL "alloca" [16] ;;
    ("drain" ::= G "ret_alloca" + 0 ;;
     "drain$b" ::= G "ret_alloca$b" ;;
     "drain$e" ::= G "ret_alloca$e") ;;
    ASSERT (V "cx" !=? 0)) ;;
   CALL "malloc" [5] ;;
   ("buf" ::= G "ret_malloc" + 0 ;;
    "buf$b" ::= G "ret_malloc$b" ;;
    "buf$e" ::= G "ret_malloc$e") ;;
   WHEN (V "buf" ==? 0) (
     G "ret_parse_lines" ::= -2 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     ("room" ::= BV.cast 32 (V "cap") ;;
      WHEN (V "room" >=? 2147483648) ("room" ::= V "room" - 4294967296) ;;
      CALL "next_line" [V "buf" + 0, V "buf$b", V "buf$e", V "room", V "cx" + 0, V "cx$b", V "cx$e"]) ;;
     IF (G "ret_next_line" ==? 0) (
       "go" ::= 0) (
       CALL "strlen" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
       "len" ::= G "ret_strlen" ;;
       ("rgo" ::= 1 ;;
        WHILE (V "rgo" ==? 1) (
          "cnd" ::= 0 ;;
          WHEN (V "cap" <? 20 &&? V "len" ==? BV.sub 64 (V "cap") 1) (
            ("$a" ::= V "buf" + BV.sub 64 (V "len") 1 ;;
             ASSERT (V "buf$b" <=? V "buf" + BV.sub 64 (V "len") 1 &&? V "buf" + BV.sub 64 (V "len") 1 + 1 <=? V "buf$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "c" !=? 10) ("cnd" ::= 1)) ;;
          IF (V "cnd" ==? 0) (
            "rgo" ::= 0) (
            "cap" ::= BV.mul 64 (V "cap") 2 ;;
            WHEN (V "cap" >? 20) ("cap" ::= 20) ;;
            CALL "realloc" [V "buf" + 0, V "buf$b", V "buf$e", V "cap"] ;;
            ("grown" ::= G "ret_realloc" + 0 ;;
             "grown$b" ::= G "ret_realloc$b" ;;
             "grown$e" ::= G "ret_realloc$e") ;;
            WHEN (V "grown" ==? 0) (
              CALL "free" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
              G "ret_parse_lines" ::= -2 ;;
              G "stk_top" ::= V "$sp" ;;
              RET) ;;
            ("buf" ::= V "grown" + 0 ;;
             "buf$b" ::= V "grown$b" ;;
             "buf$e" ::= V "grown$e") ;;
            "room" ::= BV.cast 32 (BV.sub 64 (V "cap") (V "len")) ;;
            WHEN (V "room" >=? 2147483648) ("room" ::= V "room" - 4294967296) ;;
            CALL "next_line" [V "buf" + V "len", V "buf$b", V "buf$e", V "room", V "cx" + 0, V "cx$b", V "cx$e"] ;;
            IF (G "ret_next_line" ==? 0) (
              "rgo" ::= 0) (
              CALL "strlen" [V "buf" + V "len", V "buf$b", V "buf$e"] ;;
              "len" ::= BV.add 64 (V "len") (G "ret_strlen"))))) ;;
       "row" ::= V "row" + 1 ;;
       WHEN (V "len" ==? BV.sub 64 (V "cap") 1) (
         ("$a" ::= V "buf" + BV.sub 64 (V "len") 1 ;;
          ASSERT (V "buf$b" <=? V "buf" + BV.sub 64 (V "len") 1 &&? V "buf" + BV.sub 64 (V "len") 1 + 1 <=? V "buf$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c" !=? 10) (
           "dgo" ::= 1 ;;
           WHILE (V "dgo" ==? 1) (
             CALL "next_line" [V "drain" + 0, V "drain$b", V "drain$e", 16, V "cx" + 0, V "cx$b", V "cx$e"] ;;
             IF (G "ret_next_line" ==? 0) (
               "dgo" ::= 0) (
               WHEN (V "err" ==? 0) ("err" ::= V "row") ;;
               CALL "strlen" [V "drain" + 0, V "drain$b", V "drain$e"] ;;
               "dlen" ::= G "ret_strlen" ;;
               WHEN (V "dlen" >? 0) (
                 ("$a" ::= V "drain" + BV.sub 64 (V "dlen") 1 ;;
                  ASSERT (V "drain$b" <=? V "drain" + BV.sub 64 (V "dlen") 1 &&? V "drain" + BV.sub 64 (V "dlen") 1 + 1 <=? V "drain$e") ;;
                  "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "c" ==? 10) ("dgo" ::= 0)))))) ;;
       ("start" ::= V "buf" + 0 ;;
        "start$b" ::= V "buf$b" ;;
        "start$e" ::= V "buf$e") ;;
       WHEN (V "row" ==? 1) (
         ("$a" ::= V "start" + 0 ;;
          ASSERT (V "start$b" <=? V "start" + 0 &&? V "start" + 0 + 1 <=? V "start$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "c" ==? 239) (
           ("$a" ::= V "start" + 1 ;;
            ASSERT (V "start$b" <=? V "start" + 1 &&? V "start" + 1 + 1 <=? V "start$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "c" ==? 187) (
             ("$a" ::= V "start" + 2 ;;
              ASSERT (V "start$b" <=? V "start" + 2 &&? V "start" + 2 + 1 <=? V "start$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "c" ==? 191) (
               "start" ::= V "start" + 3 ;;
               "start$b" ::= V "start$b" ;;
               "start$e" ::= V "start$e")))) ;;
       CALL "skip_blank" [V "start" + 0, V "start$b", V "start$e"] ;;
       CALL "trim_right" [G "ret_skip_blank" + 0, G "ret_skip_blank$b", G "ret_skip_blank$e", V "buf" + V "len", V "buf$b", V "buf$e"] ;;
       ("start" ::= G "ret_trim_right" + 0 ;;
        "start$b" ::= G "ret_trim_right$b" ;;
        "start$e" ::= G "ret_trim_right$e") ;;
       ("$a" ::= V "start" + 0 ;;
        ASSERT (V "start$b" <=? V "start" + 0 &&? V "start" + 0 + 1 <=? V "start$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       CALL "find_char" [G "g_lead" + 0, G "g_lead$b", G "g_lead$e", V "c"] ;;
       IF (G "ret_find_char" !=? 0) (
         SKIP) (
         ("$a" ::= V "last" + 0 ;;
          ASSERT (V "last$b" <=? V "last" + 0 &&? V "last" + 0 + 1 <=? V "last$e") ;;
          "k" ::= A "mem" (V "$a") + 256 * 0) ;;
         "ml" ::= 0 ;;
         WHEN (V "k" !=? 0) (
           ("$a" ::= V "start" + 0 ;;
            ASSERT (V "start$b" <=? V "start" + 0 &&? V "start" + 0 + 1 <=? V "start$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "c" !=? 0 &&? V "buf" <? V "start") ("ml" ::= 1)) ;;
         IF (V "ml" ==? 1) (
           CALL "find_stop" [V "start" + 0, V "start$b", V "start$e", 0, 0, 0] ;;
           ("e" ::= G "ret_find_stop" + 0 ;;
            "e$b" ::= G "ret_find_stop$b" ;;
            "e$e" ::= G "ret_find_stop$e") ;;
           ("$v" ::= 0 ;;
            "$a" ::= V "e" + 0 ;;
            ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           CALL "trim_right" [V "start" + 0, V "start$b", V "start$e", V "e" + 0, V "e$b", V "e$e"] ;;
           CALL "on_pair" [V "rec" + 0, V "rec$b", V "rec$e", V "group" + 0, V "group$b", V "group$e", V "last" + 0, V "last$b", V "last$e", V "start" + 0, V "start$b", V "start$e"] ;;
           WHEN (G "ret_on_pair" ==? 0 &&? V "err" ==? 0) ("err" ::= V "row")) (
           ("$a" ::= V "start" + 0 ;;
            ASSERT (V "start$b" <=? V "start" + 0 &&? V "start" + 0 + 1 <=? V "start$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           IF (V "c" ==? 91) (
             CALL "find_stop" [V "start" + 1, V "start$b", V "start$e", G "g_close" + 0, G "g_close$b", G "g_close$e"] ;;
             ("e" ::= G "ret_find_stop" + 0 ;;
              "e$b" ::= G "ret_find_stop$b" ;;
              "e$e" ::= G "ret_find_stop$e") ;;
             ("$a" ::= V "e" + 0 ;;
              ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             IF (V "c" ==? 93) (
               ("$v" ::= 0 ;;
                "$a" ::= V "e" + 0 ;;
                ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               CALL "copy_bounded" [V "group" + 0, V "group$b", V "group$e", V "start" + 1, V "start$b", V "start$e", 50] ;;
               "$v" ::= 0 ;;
               "$a" ::= V "last" + 0 ;;
               ASSERT (V "last$b" <=? V "last" + 0 &&? V "last" + 0 + 1 <=? V "last$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) (
               WHEN (V "err" ==? 0) ("err" ::= V "row"))) (
             ("$a" ::= V "start" + 0 ;;
              ASSERT (V "start$b" <=? V "start" + 0 &&? V "start" + 0 + 1 <=? V "start$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "c" !=? 0) (
               CALL "find_stop" [V "start" + 0, V "start$b", V "start$e", G "g_sep" + 0, G "g_sep$b", G "g_sep$e"] ;;
               ("e" ::= G "ret_find_stop" + 0 ;;
                "e$b" ::= G "ret_find_stop$b" ;;
                "e$e" ::= G "ret_find_stop$e") ;;
               "eq" ::= 0 ;;
               ("$a" ::= V "e" + 0 ;;
                ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
                "c" ::= A "mem" (V "$a") + 256 * 0) ;;
               IF (V "c" ==? 61) (
                 "eq" ::= 1) (
                 ("$a" ::= V "e" + 0 ;;
                  ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
                  "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "c" ==? 58) ("eq" ::= 1)) ;;
               IF (V "eq" ==? 1) (
                 ("$v" ::= 0 ;;
                  "$a" ::= V "e" + 0 ;;
                  ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  SKIP) ;;
                 CALL "trim_right" [V "start" + 0, V "start$b", V "start$e", V "e" + 0, V "e$b", V "e$e"] ;;
                 ("key" ::= G "ret_trim_right" + 0 ;;
                  "key$b" ::= G "ret_trim_right$b" ;;
                  "key$e" ::= G "ret_trim_right$e") ;;
                 ("val" ::= V "e" + 1 ;;
                  "val$b" ::= V "e$b" ;;
                  "val$e" ::= V "e$e") ;;
                 CALL "find_stop" [V "val" + 0, V "val$b", V "val$e", 0, 0, 0] ;;
                 ("e" ::= G "ret_find_stop" + 0 ;;
                  "e$b" ::= G "ret_find_stop$b" ;;
                  "e$e" ::= G "ret_find_stop$e") ;;
                 ("$v" ::= 0 ;;
                  "$a" ::= V "e" + 0 ;;
                  ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  SKIP) ;;
                 CALL "skip_blank" [V "val" + 0, V "val$b", V "val$e"] ;;
                 ("val" ::= G "ret_skip_blank" + 0 ;;
                  "val$b" ::= G "ret_skip_blank$b" ;;
                  "val$e" ::= G "ret_skip_blank$e") ;;
                 CALL "trim_right" [V "val" + 0, V "val$b", V "val$e", V "e" + 0, V "e$b", V "e$e"] ;;
                 CALL "copy_bounded" [V "last" + 0, V "last$b", V "last$e", V "key" + 0, V "key$b", V "key$e", 50] ;;
                 CALL "on_pair" [V "rec" + 0, V "rec$b", V "rec$e", V "group" + 0, V "group$b", V "group$e", V "key" + 0, V "key$b", V "key$e", V "val" + 0, V "val$b", V "val$e"] ;;
                 WHEN (G "ret_on_pair" ==? 0 &&? V "err" ==? 0) ("err" ::= V "row")) (
                 WHEN (V "err" ==? 0) ("err" ::= V "row")))))))) ;;
   CALL "free" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
   G "ret_parse_lines" ::= V "err" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

def next_lineBody : Cmd :=
  ("$a" ::= V "cx" + 0 ;;
   ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
   "cur" ::= A "mem" (V "$a") ;;
   "cur$b" ::= A "mbase" (V "$a") ;;
   "cur$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 8 <=? V "cx$e") ;;
   "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("dp" ::= V "dst" + 0 ;;
   "dp$b" ::= V "dst$b" ;;
   "dp$e" ::= V "dst$e") ;;
  WHEN (V "left" ==? 0 ||? V "room" <? 2) (
    (G "ret_next_line" ::= 0 ;;
     G "ret_next_line$b" ::= 0 ;;
     G "ret_next_line$e" ::= 0) ;;
    RET) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "room" >? 1 &&? V "left" !=? 0) (
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 1 <=? V "cur$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("cur" ::= V "cur" + 1 ;;
     "cur$b" ::= V "cur$b" ;;
     "cur$e" ::= V "cur$e") ;;
    "left" ::= BV.sub 64 (V "left") 1 ;;
    ("$v" ::= V "c" ;;
     "$a" ::= V "dp" + 0 ;;
     ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("dp" ::= V "dp" + 1 ;;
     "dp$b" ::= V "dp$b" ;;
     "dp$e" ::= V "dp$e") ;;
    IF (V "c" ==? 10) ("go" ::= 0) ("room" ::= V "room" - 1)) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "dp" + 0 ;;
   ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= V "cur" ;;
   "$a" ::= V "cx" + 0 ;;
   ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
   "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "left" ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 8 <=? V "cx$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_next_line" ::= V "dst" + 0 ;;
   G "ret_next_line$b" ::= V "dst$b" ;;
   G "ret_next_line$e" ::= V "dst$e") ;;
  RET

def fold_textBody : Cmd :=
  "i" ::= 0 ;;
  ("$a" ::= V "s" + V "i" ;;
   ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "c" !=? 0) (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    "h" ::= BV.add 32 (BV.mul 32 (V "h") 31) (V "c") ;;
    "i" ::= BV.add 64 (V "i") 1 ;;
    "$a" ::= V "s" + V "i" ;;
    ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_fold_text" ::= BV.add 32 (BV.mul 32 (V "h") 31) 1 ;;
  RET

def parse_text_nBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [16] ;;
   ("cx" ::= G "ret_alloca" + 0 ;;
    "cx$b" ::= G "ret_alloca$b" ;;
    "cx$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "text" ;;
    "$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "text$b" ;;
    "mend"⟦V "$a"⟧ ::= V "text$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
   ("$v" ::= V "text_len" ;;
    "$a" ::= V "cx" + 8 ;;
    ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 8 <=? V "cx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "parse_lines" [V "cx" + 0, V "cx$b", V "cx$e", V "rec" + 0, V "rec$b", V "rec$e"] ;;
   G "ret_parse_text_n" ::= G "ret_parse_lines" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def parse_textBody : Cmd :=
  CALL "strlen" [V "text" + 0, V "text$b", V "text$e"] ;;
  CALL "parse_text_n" [V "text" + 0, V "text$b", V "text$e", G "ret_strlen", V "rec" + 0, V "rec$b", V "rec$e"] ;;
  G "ret_parse_text" ::= G "ret_parse_text_n" ;;
  RET

def on_pairBody : Cmd :=
  ("$a" ::= V "rec" + 0 ;;
   ASSERT (V "rec$b" <=? V "rec" + 0 &&? V "rec" + 0 + 4 <=? V "rec$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$v" ::= BV.add 32 (V "n") 1 ;;
   "$a" ::= V "rec" + 0 ;;
   ASSERT (V "rec$b" <=? V "rec" + 0 &&? V "rec" + 0 + 4 <=? V "rec$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (("$a" ::= V "rec" + 4 ;;
    ASSERT (V "rec$b" <=? V "rec" + 4 &&? V "rec" + 4 + 4 <=? V "rec$e") ;;
    "h" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   CALL "fold_text" [V "h", V "group" + 0, V "group$b", V "group$e"] ;;
   "$v" ::= G "ret_fold_text" ;;
   "$a" ::= V "rec" + 4 ;;
   ASSERT (V "rec$b" <=? V "rec" + 4 &&? V "rec" + 4 + 4 <=? V "rec$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (("$a" ::= V "rec" + 4 ;;
    ASSERT (V "rec$b" <=? V "rec" + 4 &&? V "rec" + 4 + 4 <=? V "rec$e") ;;
    "h" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   CALL "fold_text" [V "h", V "k" + 0, V "k$b", V "k$e"] ;;
   "$v" ::= G "ret_fold_text" ;;
   "$a" ::= V "rec" + 4 ;;
   ASSERT (V "rec$b" <=? V "rec" + 4 &&? V "rec" + 4 + 4 <=? V "rec$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (("$a" ::= V "rec" + 4 ;;
    ASSERT (V "rec$b" <=? V "rec" + 4 &&? V "rec" + 4 + 4 <=? V "rec$e") ;;
    "h" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   CALL "fold_text" [V "h", V "v" + 0, V "v$b", V "v$e"] ;;
   "$v" ::= G "ret_fold_text" ;;
   "$a" ::= V "rec" + 4 ;;
   ASSERT (V "rec$b" <=? V "rec" + 4 &&? V "rec" + 4 + 4 <=? V "rec$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$a" ::= V "v" + 0 ;;
   ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 1 <=? V "v$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "c" !=? 33) (
    G "ret_on_pair" ::= 1 ;;
    RET) (
    G "ret_on_pair" ::= 0 ;;
    RET)

/-- The text reader of the library code over the whole input (`parse_text_n`,
`n` bytes), with its line buffer on the heap: 5 bytes at first, doubled with
`realloc` (up to 20 bytes) while a line fills it without a `'\n'`. The
callback is the harness's recording `on_pair`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_is_blank" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("ret_trim_right" : GVar), ("ret_trim_right$b" : GVar), ("ret_trim_right$e" : GVar), ("ret_skip_blank" : GVar), ("ret_skip_blank$b" : GVar), ("ret_skip_blank$e" : GVar), ("ret_find_stop" : GVar), ("ret_find_stop$b" : GVar), ("ret_find_stop$e" : GVar), ("ret_copy_bounded" : GVar), ("ret_copy_bounded$b" : GVar), ("ret_copy_bounded$e" : GVar), ("g_lead" : GVar), ("g_lead$b" : GVar), ("g_lead$e" : GVar), ("g_inl" : GVar), ("g_inl$b" : GVar), ("g_inl$e" : GVar), ("g_close" : GVar), ("g_close$b" : GVar), ("g_close$e" : GVar), ("g_sep" : GVar), ("g_sep$b" : GVar), ("g_sep$e" : GVar), ("ret_fold_text" : GVar), ("ret_next_line" : GVar), ("ret_next_line$b" : GVar), ("ret_next_line$e" : GVar), ("ret_parse_lines" : GVar), ("ret_parse_text_n" : GVar), ("ret_parse_text" : GVar), ("ret_on_pair" : GVar), ("h_r" : GVar), ("h_rec" : GVar), ("h_rec$b" : GVar), ("h_rec$e" : GVar)]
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
    (("parse_lines", proc ["cx", "cx$b", "cx$e", "rec", "rec$b", "rec$e"] [("buf" : Var), ("buf$b" : Var), ("buf$e" : Var), ("group" : Var), ("group$b" : Var), ("group$e" : Var), ("last" : Var), ("last$b" : Var), ("last$e" : Var), ("drain" : Var), ("drain$b" : Var), ("drain$e" : Var), ("start" : Var), ("start$b" : Var), ("start$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("key" : Var), ("key$b" : Var), ("key$e" : Var), ("val" : Var), ("val$b" : Var), ("val$e" : Var), ("cap" : Var), ("len" : Var), ("row" : Var), ("err" : Var), ("c" : Var), ("k" : Var), ("ml" : Var), ("eq" : Var), ("go" : Var), ("dgo" : Var), ("dlen" : Var), ("room" : Var), ("grown" : Var), ("grown$b" : Var), ("grown$e" : Var), ("rgo" : Var), ("cnd" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] parse_linesBody) : PName × Proc),
    (("is_blank", proc ["c"] ["$a", "$v"] is_blankBody) : PName × Proc),
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["i", "x", "go", "$a", "$v"] find_charBody) : PName × Proc),
    (("trim_right", proc ["s", "s$b", "s$e", "e", "e$b", "e$e"] ["c", "go", "$a", "$v"] trim_rightBody) : PName × Proc),
    (("skip_blank", proc ["s", "s$b", "s$e"] ["c", "go", "$a", "$v"] skip_blankBody) : PName × Proc),
    (("find_stop", proc ["s", "s$b", "s$e", "stops", "stops$b", "stops$e"] ["c", "go", "hit", "prev_blank", "$a", "$v"] find_stopBody) : PName × Proc),
    (("copy_bounded", proc ["dst", "dst$b", "dst$e", "src", "src$b", "src$e", "size"] ["i", "c", "go", "$a", "$v"] copy_boundedBody) : PName × Proc),
    (("next_line", proc ["dst", "dst$b", "dst$e", "room", "cx", "cx$b", "cx$e"] ["cur", "cur$b", "cur$e", "dp", "dp$b", "dp$e", "left", "c", "go", "$a", "$v"] next_lineBody) : PName × Proc),
    (("fold_text", proc ["h", "s", "s$b", "s$e"] ["i", "c", "$a", "$v"] fold_textBody) : PName × Proc),
    (("parse_text_n", proc ["text", "text$b", "text$e", "text_len", "rec", "rec$b", "rec$e"] ["cx", "cx$b", "cx$e", "$a", "$v", "$sp"] parse_text_nBody) : PName × Proc),
    (("parse_text", proc ["text", "text$b", "text$e", "rec", "rec$b", "rec$e"] ["$a", "$v"] parse_textBody) : PName × Proc),
    (("on_pair", proc ["rec", "rec$b", "rec$e", "group", "group$b", "group$e", "k", "k$b", "k$e", "v", "v$b", "v$e"] ["n", "h", "c", "$a", "$v"] on_pairBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T524
