/-
  memsafe benchmark `memsafe_025`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T025Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T025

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
  CALL "malloc" [BV.add 64 (G "$n") 1] ;;
  (G "h_text" ::= G "ret_malloc" + 0 ;;
   G "h_text$b" ::= G "ret_malloc$b" ;;
   G "h_text$e" ::= G "ret_malloc$e") ;;
  WHEN (G "h_text" !=? 0) (
    CALL "memcpy" [G "h_text" + 0, G "h_text$b", G "h_text$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
    ("$v" ::= 0 ;;
     "$a" ::= G "h_text" + G "$n" ;;
     ASSERT (G "h_text$b" <=? G "h_text" + G "$n" &&? G "h_text" + G "$n" + 1 <=? G "h_text$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    CALL "squeeze" [G "h_text" + 0, G "h_text$b", G "h_text$e"])

def skip_line_noteBody : Cmd :=
  (("$a" ::= V "input" + 0 ;;
    ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   ("p" ::= V "p" + 2 ;;
    "p$b" ::= V "p$b" ;;
    "p$e" ::= V "p$e") ;;
   "$v" ::= V "p" ;;
   "$a" ::= V "input" + 0 ;;
   ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
  (("$a" ::= V "input" + 0 ;;
    ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "c" !=? 0) (
    (("$a" ::= V "input" + 0 ;;
      ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
      "p" ::= A "mem" (V "$a") ;;
      "p$b" ::= A "mbase" (V "$a") ;;
      "p$e" ::= A "mend" (V "$a")) ;;
     "$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" ==? 10) (
      (("$a" ::= V "input" + 0 ;;
        ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
        "p" ::= A "mem" (V "$a") ;;
        "p$b" ::= A "mbase" (V "$a") ;;
        "p$e" ::= A "mend" (V "$a")) ;;
       ("p" ::= V "p" + 1 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       "$v" ::= V "p" ;;
       "$a" ::= V "input" + 0 ;;
       ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
      RET) ;;
    (("$a" ::= V "input" + 0 ;;
      ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
      "p" ::= A "mem" (V "$a") ;;
      "p$b" ::= A "mbase" (V "$a") ;;
      "p$e" ::= A "mend" (V "$a")) ;;
     ("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "$v" ::= V "p" ;;
     "$a" ::= V "input" + 0 ;;
     ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
    ("$a" ::= V "input" + 0 ;;
     ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0)

def skip_block_noteBody : Cmd :=
  (("$a" ::= V "input" + 0 ;;
    ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   ("p" ::= V "p" + 2 ;;
    "p$b" ::= V "p$b" ;;
    "p$e" ::= V "p$e") ;;
   "$v" ::= V "p" ;;
   "$a" ::= V "input" + 0 ;;
   ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
  (("$a" ::= V "input" + 0 ;;
    ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "c" !=? 0) (
    (("$a" ::= V "input" + 0 ;;
      ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
      "p" ::= A "mem" (V "$a") ;;
      "p$b" ::= A "mbase" (V "$a") ;;
      "p$e" ::= A "mend" (V "$a")) ;;
     "$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" ==? 42) (
      (("$a" ::= V "input" + 0 ;;
        ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
        "p" ::= A "mem" (V "$a") ;;
        "p$b" ::= A "mbase" (V "$a") ;;
        "p$e" ::= A "mend" (V "$a")) ;;
       "$a" ::= V "p" + 1 ;;
       ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" ==? 47) (
        (("$a" ::= V "input" + 0 ;;
          ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
          "p" ::= A "mem" (V "$a") ;;
          "p$b" ::= A "mbase" (V "$a") ;;
          "p$e" ::= A "mend" (V "$a")) ;;
         ("p" ::= V "p" + 2 ;;
          "p$b" ::= V "p$b" ;;
          "p$e" ::= V "p$e") ;;
         "$v" ::= V "p" ;;
         "$a" ::= V "input" + 0 ;;
         ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
        RET)) ;;
    (("$a" ::= V "input" + 0 ;;
      ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
      "p" ::= A "mem" (V "$a") ;;
      "p$b" ::= A "mbase" (V "$a") ;;
      "p$e" ::= A "mend" (V "$a")) ;;
     ("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "$v" ::= V "p" ;;
     "$a" ::= V "input" + 0 ;;
     ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
    ("$a" ::= V "input" + 0 ;;
     ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0)

def copy_quotedBody : Cmd :=
  (("$a" ::= V "input" + 0 ;;
    ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "output" + 0 ;;
   ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
   "q" ::= A "mem" (V "$a") ;;
   "q$b" ::= A "mbase" (V "$a") ;;
   "q$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  (("$a" ::= V "input" + 0 ;;
    ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   ("p" ::= V "p" + 1 ;;
    "p$b" ::= V "p$b" ;;
    "p$e" ::= V "p$e") ;;
   "$v" ::= V "p" ;;
   "$a" ::= V "input" + 0 ;;
   ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
  (("$a" ::= V "output" + 0 ;;
    ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   ("p" ::= V "p" + 1 ;;
    "p$b" ::= V "p$b" ;;
    "p$e" ::= V "p$e") ;;
   "$v" ::= V "p" ;;
   "$a" ::= V "output" + 0 ;;
   ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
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
  (("$a" ::= V "input" + 0 ;;
    ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "c" !=? 0) (
    (("$a" ::= V "input" + 0 ;;
      ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
      "p" ::= A "mem" (V "$a") ;;
      "p$b" ::= A "mbase" (V "$a") ;;
      "p$e" ::= A "mend" (V "$a")) ;;
     "$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= V "output" + 0 ;;
     ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    ("$v" ::= V "c" ;;
     "$a" ::= V "q" + 0 ;;
     ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "input" + 0 ;;
      ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
      "p" ::= A "mem" (V "$a") ;;
      "p$b" ::= A "mbase" (V "$a") ;;
      "p$e" ::= A "mend" (V "$a")) ;;
     "$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "c" ==? 34) (
      ("$a" ::= V "output" + 0 ;;
       ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
       "q" ::= A "mem" (V "$a") ;;
       "q$b" ::= A "mbase" (V "$a") ;;
       "q$e" ::= A "mend" (V "$a")) ;;
      ("$v" ::= 34 ;;
       "$a" ::= V "q" + 0 ;;
       ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      (("$a" ::= V "input" + 0 ;;
        ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
        "p" ::= A "mem" (V "$a") ;;
        "p$b" ::= A "mbase" (V "$a") ;;
        "p$e" ::= A "mend" (V "$a")) ;;
       ("p" ::= V "p" + 1 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       "$v" ::= V "p" ;;
       "$a" ::= V "input" + 0 ;;
       ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
      (("$a" ::= V "output" + 0 ;;
        ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
        "p" ::= A "mem" (V "$a") ;;
        "p$b" ::= A "mbase" (V "$a") ;;
        "p$e" ::= A "mend" (V "$a")) ;;
       ("p" ::= V "p" + 1 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       "$v" ::= V "p" ;;
       "$a" ::= V "output" + 0 ;;
       ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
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
      RET) (
      (("$a" ::= V "input" + 0 ;;
        ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
        "p" ::= A "mem" (V "$a") ;;
        "p$b" ::= A "mbase" (V "$a") ;;
        "p$e" ::= A "mend" (V "$a")) ;;
       "$a" ::= V "p" + 0 ;;
       ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "c" ==? 92) (
        (("$a" ::= V "input" + 0 ;;
          ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
          "p" ::= A "mem" (V "$a") ;;
          "p$b" ::= A "mbase" (V "$a") ;;
          "p$e" ::= A "mend" (V "$a")) ;;
         "$a" ::= V "p" + 1 ;;
         ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "c" ==? 34) (
          (("$a" ::= V "input" + 0 ;;
            ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
            "p" ::= A "mem" (V "$a") ;;
            "p$b" ::= A "mbase" (V "$a") ;;
            "p$e" ::= A "mend" (V "$a")) ;;
           "$a" ::= V "p" + 1 ;;
           ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "output" + 0 ;;
           ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
           "q" ::= A "mem" (V "$a") ;;
           "q$b" ::= A "mbase" (V "$a") ;;
           "q$e" ::= A "mend" (V "$a")) ;;
          ("$v" ::= V "c" ;;
           "$a" ::= V "q" + 1 ;;
           ASSERT (V "q$b" <=? V "q" + 1 &&? V "q" + 1 + 1 <=? V "q$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          (("$a" ::= V "input" + 0 ;;
            ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
            "p" ::= A "mem" (V "$a") ;;
            "p$b" ::= A "mbase" (V "$a") ;;
            "p$e" ::= A "mend" (V "$a")) ;;
           ("p" ::= V "p" + 1 ;;
            "p$b" ::= V "p$b" ;;
            "p$e" ::= V "p$e") ;;
           "$v" ::= V "p" ;;
           "$a" ::= V "input" + 0 ;;
           ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
          ("$a" ::= V "output" + 0 ;;
           ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
           "p" ::= A "mem" (V "$a") ;;
           "p$b" ::= A "mbase" (V "$a") ;;
           "p$e" ::= A "mend" (V "$a")) ;;
          ("p" ::= V "p" + 1 ;;
           "p$b" ::= V "p$b" ;;
           "p$e" ::= V "p$e") ;;
          "$v" ::= V "p" ;;
          "$a" ::= V "output" + 0 ;;
          ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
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
          SKIP))) ;;
    (("$a" ::= V "input" + 0 ;;
      ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
      "p" ::= A "mem" (V "$a") ;;
      "p$b" ::= A "mbase" (V "$a") ;;
      "p$e" ::= A "mend" (V "$a")) ;;
     ("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "$v" ::= V "p" ;;
     "$a" ::= V "input" + 0 ;;
     ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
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
    (("$a" ::= V "output" + 0 ;;
      ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
      "p" ::= A "mem" (V "$a") ;;
      "p$b" ::= A "mbase" (V "$a") ;;
      "p$e" ::= A "mend" (V "$a")) ;;
     ("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "$v" ::= V "p" ;;
     "$a" ::= V "output" + 0 ;;
     ASSERT (V "output$b" <=? V "output" + 0 &&? V "output" + 0 + 8 <=? V "output$e") ;;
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
    ("$a" ::= V "input" + 0 ;;
     ASSERT (V "input$b" <=? V "input" + 0 &&? V "input" + 0 + 8 <=? V "input$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0)

def squeezeBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("js" ::= G "ret_alloca" + 0 ;;
    "js$b" ::= G "ret_alloca$b" ;;
    "js$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= V "text" ;;
    "$a" ::= V "js" + 0 ;;
    ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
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
   CALL "alloca" [8] ;;
   ("is" ::= G "ret_alloca" + 0 ;;
    "is$b" ::= G "ret_alloca$b" ;;
    "is$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "js" + 0 ;;
    ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   ("$v" ::= V "p" ;;
    "$a" ::= V "is" + 0 ;;
    ASSERT (V "is$b" <=? V "is" + 0 &&? V "is" + 0 + 8 <=? V "is$e") ;;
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
   ("$a" ::= V "js" + 0 ;;
    ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
    "p" ::= A "mem" (V "$a") ;;
    "p$b" ::= A "mbase" (V "$a") ;;
    "p$e" ::= A "mend" (V "$a")) ;;
   WHEN (V "p" ==? 0) (
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("$a" ::= V "js" + 0 ;;
     ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
     "p" ::= A "mem" (V "$a") ;;
     "p$b" ::= A "mbase" (V "$a") ;;
     "p$e" ::= A "mend" (V "$a")) ;;
    "$a" ::= V "p" + 0 ;;
    ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHILE (V "c" !=? 0) (
     (("$a" ::= V "js" + 0 ;;
       ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
       "p" ::= A "mem" (V "$a") ;;
       "p$b" ::= A "mbase" (V "$a") ;;
       "p$e" ::= A "mend" (V "$a")) ;;
      "$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "c" ==? 32 ||? V "c" ==? 9 ||? V "c" ==? 13 ||? V "c" ==? 10) (
       ("$a" ::= V "js" + 0 ;;
        ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
        "p" ::= A "mem" (V "$a") ;;
        "p$b" ::= A "mbase" (V "$a") ;;
        "p$e" ::= A "mend" (V "$a")) ;;
       ("p" ::= V "p" + 1 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       "$v" ::= V "p" ;;
       "$a" ::= V "js" + 0 ;;
       ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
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
       SKIP) (
       IF (V "c" ==? 47) (
         (("$a" ::= V "js" + 0 ;;
           ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
           "p" ::= A "mem" (V "$a") ;;
           "p$b" ::= A "mbase" (V "$a") ;;
           "p$e" ::= A "mend" (V "$a")) ;;
          "$a" ::= V "p" + 1 ;;
          ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (V "c" ==? 47) (
           CALL "skip_line_note" [V "js" + 0, V "js$b", V "js$e"]) (
           (("$a" ::= V "js" + 0 ;;
             ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
             "p" ::= A "mem" (V "$a") ;;
             "p$b" ::= A "mbase" (V "$a") ;;
             "p$e" ::= A "mend" (V "$a")) ;;
            "$a" ::= V "p" + 1 ;;
            ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           IF (V "c" ==? 42) (
             CALL "skip_block_note" [V "js" + 0, V "js$b", V "js$e"]) (
             ("$a" ::= V "js" + 0 ;;
              ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
              "p" ::= A "mem" (V "$a") ;;
              "p$b" ::= A "mbase" (V "$a") ;;
              "p$e" ::= A "mend" (V "$a")) ;;
             ("p" ::= V "p" + 1 ;;
              "p$b" ::= V "p$b" ;;
              "p$e" ::= V "p$e") ;;
             "$v" ::= V "p" ;;
             "$a" ::= V "js" + 0 ;;
             ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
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
             SKIP))) (
         IF (V "c" ==? 34) (
           CALL "copy_quoted" [V "js" + 0, V "js$b", V "js$e", V "is" + 0, V "is$b", V "is$e"]) (
           (("$a" ::= V "js" + 0 ;;
             ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
             "p" ::= A "mem" (V "$a") ;;
             "p$b" ::= A "mbase" (V "$a") ;;
             "p$e" ::= A "mend" (V "$a")) ;;
            "$a" ::= V "p" + 0 ;;
            ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
           ("$a" ::= V "is" + 0 ;;
            ASSERT (V "is$b" <=? V "is" + 0 &&? V "is" + 0 + 8 <=? V "is$e") ;;
            "q" ::= A "mem" (V "$a") ;;
            "q$b" ::= A "mbase" (V "$a") ;;
            "q$e" ::= A "mend" (V "$a")) ;;
           ("$v" ::= V "c" ;;
            "$a" ::= V "q" + 0 ;;
            ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           (("$a" ::= V "js" + 0 ;;
             ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
             "p" ::= A "mem" (V "$a") ;;
             "p$b" ::= A "mbase" (V "$a") ;;
             "p$e" ::= A "mend" (V "$a")) ;;
            ("p" ::= V "p" + 1 ;;
             "p$b" ::= V "p$b" ;;
             "p$e" ::= V "p$e") ;;
            "$v" ::= V "p" ;;
            "$a" ::= V "js" + 0 ;;
            ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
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
           ("$a" ::= V "is" + 0 ;;
            ASSERT (V "is$b" <=? V "is" + 0 &&? V "is" + 0 + 8 <=? V "is$e") ;;
            "p" ::= A "mem" (V "$a") ;;
            "p$b" ::= A "mbase" (V "$a") ;;
            "p$e" ::= A "mend" (V "$a")) ;;
           ("p" ::= V "p" + 1 ;;
            "p$b" ::= V "p$b" ;;
            "p$e" ::= V "p$e") ;;
           "$v" ::= V "p" ;;
           "$a" ::= V "is" + 0 ;;
           ASSERT (V "is$b" <=? V "is" + 0 &&? V "is" + 0 + 8 <=? V "is$e") ;;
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
           SKIP))) ;;
     ("$a" ::= V "js" + 0 ;;
      ASSERT (V "js$b" <=? V "js" + 0 &&? V "js" + 0 + 8 <=? V "js$e") ;;
      "p" ::= A "mem" (V "$a") ;;
      "p$b" ::= A "mbase" (V "$a") ;;
      "p$e" ::= A "mend" (V "$a")) ;;
     "$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "is" + 0 ;;
    ASSERT (V "is$b" <=? V "is" + 0 &&? V "is" + 0 + 8 <=? V "is$e") ;;
    "q" ::= A "mem" (V "$a") ;;
    "q$b" ::= A "mbase" (V "$a") ;;
    "q$e" ::= A "mend" (V "$a")) ;;
   "$v" ::= 0 ;;
   "$a" ::= V "q" + 0 ;;
   ASSERT (V "q$b" <=? V "q" + 0 &&? V "q" + 0 + 1 <=? V "q$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "stk_top" ::= V "$sp"

/-- The in-place whitespace and comment remover of the library code on a
NUL-terminated heap copy of the input. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_text" : GVar), ("h_text$b" : GVar), ("h_text$e" : GVar)]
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
    (("skip_line_note", proc ["input", "input$b", "input$e"] ["p", "p$b", "p$e", "c", "$a", "$v"] skip_line_noteBody) : PName × Proc),
    (("skip_block_note", proc ["input", "input$b", "input$e"] ["p", "p$b", "p$e", "c", "$a", "$v"] skip_block_noteBody) : PName × Proc),
    (("copy_quoted", proc ["input", "input$b", "input$e", "output", "output$b", "output$e"] ["p", "p$b", "p$e", "q", "q$b", "q$e", "c", "$a", "$v"] copy_quotedBody) : PName × Proc),
    (("squeeze", proc ["text", "text$b", "text$e"] ["js", "js$b", "js$e", "is", "is$b", "is$e", "p", "p$b", "p$e", "q", "q$b", "q$e", "c", "$a", "$v", "$sp"] squeezeBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T025
