/-
  memsafe benchmark `memsafe_863`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T863Wf.lean`.

  SPDX-License-Identifier: Apache-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T863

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
   (CALL "malloc" [1024] ;;
    (G "h_log" ::= G "ret_malloc" + 0 ;;
     G "h_log$b" ::= G "ret_malloc$b" ;;
     G "h_log$e" ::= G "ret_malloc$e") ;;
    G "h_nl" ::= 0) ;;
   IF (G "$n" ==? 0) (
     G "h_stage" ::= 0) (
     G "h_stage" ::= 1 ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     "ck" ::= V "x" % 64 + 1 ;;
     "m" ::= G "$n" - 1 ;;
     (CALL "malloc" [56] ;;
      G "h_x" ::= G "ret_malloc" + 0 ;;
      G "h_x$b" ::= G "ret_malloc$b" ;;
      G "h_x$e" ::= G "ret_malloc$e") ;;
     CALL "enc_init" [G "h_x" + 0, G "h_x$b", G "h_x$e"] ;;
     (CALL "malloc" [65 * (V "m" / 48 + 2)] ;;
      G "h_out" ::= G "ret_malloc" + 0 ;;
      G "h_out$b" ::= G "ret_malloc$b" ;;
      G "h_out$e" ::= G "ret_malloc$e") ;;
     (CALL "alloca" [4] ;;
      G "h_olp" ::= G "ret_alloca" + 0 ;;
      G "h_olp$b" ::= G "ret_alloca$b" ;;
      G "h_olp$e" ::= G "ret_alloca$e") ;;
     G "h_tot" ::= 0 ;;
     "off" ::= 0 ;;
     WHILE (V "off" <? V "m") (
       IF (V "m" - V "off" <? V "ck") ("k" ::= V "m" - V "off") ("k" ::= V "ck") ;;
       CALL "enc_update" [G "h_x" + 0, G "h_x$b", G "h_x$e", G "h_out" + G "h_tot", G "h_out$b", G "h_out$e", G "h_olp" + 0, G "h_olp$b", G "h_olp$e", G "$in" + (1 + V "off"), G "$in$b", G "$in$e", V "k"] ;;
       ("$a" ::= G "h_olp" + 0 ;;
        ASSERT (G "h_olp$b" <=? G "h_olp" + 0 &&? G "h_olp" + 0 + 4 <=? G "h_olp$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
       WHEN (G "h_nl" <? 128) (
         ("$v" ::= BV.cast 64 (V "x") ;;
          "$a" ::= G "h_log" + 8 * G "h_nl" ;;
          ASSERT (G "h_log$b" <=? G "h_log" + 8 * G "h_nl" &&? G "h_log" + 8 * G "h_nl" + 8 <=? G "h_log$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
          "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
          "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
          "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
          SKIP) ;;
         G "h_nl" ::= G "h_nl" + 1) ;;
       ("$a" ::= G "h_olp" + 0 ;;
        ASSERT (G "h_olp$b" <=? G "h_olp" + 0 &&? G "h_olp" + 0 + 4 <=? G "h_olp$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
       G "h_tot" ::= G "h_tot" + V "x" ;;
       "off" ::= V "off" + V "k") ;;
     CALL "enc_final" [G "h_x" + 0, G "h_x$b", G "h_x$e", G "h_out" + G "h_tot", G "h_out$b", G "h_out$e", G "h_olp" + 0, G "h_olp$b", G "h_olp$e"] ;;
     ("$a" ::= G "h_olp" + 0 ;;
      ASSERT (G "h_olp$b" <=? G "h_olp" + 0 &&? G "h_olp" + 0 + 4 <=? G "h_olp$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
     G "h_tot" ::= G "h_tot" + V "x")) ;;
  G "stk_top" ::= V "$sp"

def enc_initBody : Cmd :=
  WHEN (56 !=? 0) (CALL "memset" [V "x" + 0, V "x$b", V "x$e", 0, 56])

def enc_updateBody : Cmd :=
  "tot" ::= 0 ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "ol" + 0 ;;
   ASSERT (V "ol$b" <=? V "ol" + 0 &&? V "ol" + 0 + 4 <=? V "ol$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  WHEN (V "n" ==? 0) RET ;;
  ("$a" ::= V "x" + 0 ;;
   ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
   "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ASSERT (V "u" <? 48) ;;
  ("$a" ::= V "x" + 0 ;;
   ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
   "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "n" <? BV.sub 64 48 (V "u")) (
    ("$a" ::= V "x" + 0 ;;
     ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
     "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$a" ::= V "x" + 4 ;;
     "$v" ::= 48 ;;
     ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("q" ::= V "q" + V "u" ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    WHEN (V "n" !=? 0) (
      CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "src" + 0, V "src$b", V "src$e", V "n"]) ;;
    ("$a" ::= V "x" + 0 ;;
     ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
     "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$v" ::= BV.add 32 (V "u") (BV.cast 32 (V "n")) ;;
     "$a" ::= V "x" + 0 ;;
     ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    RET) ;;
  ("$a" ::= V "x" + 0 ;;
   ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
   "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "u" !=? 0) (
    ("$a" ::= V "x" + 0 ;;
     ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
     "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    "need" ::= BV.sub 64 48 (V "u") ;;
    ("$a" ::= V "x" + 0 ;;
     ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
     "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$a" ::= V "x" + 4 ;;
     "$v" ::= 48 ;;
     ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("q" ::= V "q" + V "u" ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    WHEN (V "need" !=? 0) (
      CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "src" + 0, V "src$b", V "src$e", V "need"]) ;;
    ("src" ::= V "src" + V "need" ;;
     "src$b" ::= V "src$b" ;;
     "src$e" ::= V "src$e") ;;
    "n" ::= BV.sub 64 (V "n") (V "need") ;;
    ("$a" ::= V "x" + 4 ;;
     "$v" ::= 48 ;;
     ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    CALL "enc_block" [V "out" + 0, V "out$b", V "out$e", V "q" + 0, V "q$b", V "q$e", 48] ;;
    "e" ::= G "ret_enc_block" ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "x" + 0 ;;
     ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("out" ::= V "out" + V "e" ;;
     "out$b" ::= V "out$b" ;;
     "out$e" ::= V "out$e") ;;
    ("$v" ::= 10 ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("out" ::= V "out" + 1 ;;
     "out$b" ::= V "out$b" ;;
     "out$e" ::= V "out$e") ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "tot" ::= BV.add 64 (V "e") 1) ;;
  WHILE (V "n" >=? 48) (
    CALL "enc_block" [V "out" + 0, V "out$b", V "out$e", V "src" + 0, V "src$b", V "src$e", 48] ;;
    "e" ::= G "ret_enc_block" ;;
    ("src" ::= V "src" + 48 ;;
     "src$b" ::= V "src$b" ;;
     "src$e" ::= V "src$e") ;;
    "n" ::= BV.sub 64 (V "n") 48 ;;
    ("out" ::= V "out" + V "e" ;;
     "out$b" ::= V "out$b" ;;
     "out$e" ::= V "out$e") ;;
    ("$v" ::= 10 ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("out" ::= V "out" + 1 ;;
     "out$b" ::= V "out$b" ;;
     "out$e" ::= V "out$e") ;;
    ("$v" ::= 0 ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    WHEN (BV.add 64 (BV.add 64 (V "tot") (V "e")) 1 <? V "tot") (
      ("$v" ::= 0 ;;
       "$a" ::= V "ol" + 0 ;;
       ASSERT (V "ol$b" <=? V "ol" + 0 &&? V "ol" + 0 + 4 <=? V "ol$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      RET) ;;
    "tot" ::= BV.add 64 (V "tot") (BV.add 64 (V "e") 1)) ;;
  WHEN (V "n" !=? 0) (
    ("$a" ::= V "x" + 4 ;;
     "$v" ::= 48 ;;
     ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    WHEN (V "n" !=? 0) (
      CALL "memcpy" [V "q" + 0, V "q$b", V "q$e", V "src" + 0, V "src$b", V "src$e", V "n"])) ;;
  ("$v" ::= BV.cast 32 (V "n") ;;
   "$a" ::= V "x" + 0 ;;
   ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  WHEN (V "tot" >? 2147483647) ("tot" ::= 0) ;;
  ("$v" ::= V "tot" ;;
   "$a" ::= V "ol" + 0 ;;
   ASSERT (V "ol$b" <=? V "ol" + 0 &&? V "ol" + 0 + 4 <=? V "ol$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  RET

def enc_finalBody : Cmd :=
  ("$a" ::= V "x" + 0 ;;
   ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
   "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "u" ==? 0) (
    ("$v" ::= 0 ;;
     "$a" ::= V "ol" + 0 ;;
     ASSERT (V "ol$b" <=? V "ol" + 0 &&? V "ol" + 0 + 4 <=? V "ol$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    RET) ;;
  ("$a" ::= V "x" + 4 ;;
   "$v" ::= 48 ;;
   ASSERT (V "$v" >=? 0 &&? V "x$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "x$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("$a" ::= V "x" + 0 ;;
   ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
   "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  CALL "enc_block" [V "out" + 0, V "out$b", V "out$e", V "q" + 0, V "q$b", V "q$e", V "u"] ;;
  "e" ::= G "ret_enc_block" ;;
  ("$v" ::= 10 ;;
   "$a" ::= V "out" + V "e" ;;
   ASSERT (V "out$b" <=? V "out" + V "e" &&? V "out" + V "e" + 1 <=? V "out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "e" ::= BV.add 64 (V "e") 1 ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "out" + V "e" ;;
   ASSERT (V "out$b" <=? V "out" + V "e" &&? V "out" + V "e" + 1 <=? V "out$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "x" + 0 ;;
   ASSERT (V "x$b" <=? V "x" + 0 &&? V "x" + 0 + 4 <=? V "x$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ASSERT (V "e" <=? 2147483647) ;;
  ("$v" ::= V "e" ;;
   "$a" ::= V "ol" + 0 ;;
   ASSERT (V "ol$b" <=? V "ol" + 0 &&? V "ol" + 0 + 4 <=? V "ol$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  RET

def enc_blockBody : Cmd :=
  "rem" ::= V "n" ;;
  "r" ::= 0 ;;
  WHILE (V "rem" !=? 0) (
    IF (V "rem" >=? 3) (
      ("$a" ::= V "src" + 0 ;;
       ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "l" ::= BV.shl 32 (V "x") 16 ;;
      ("$a" ::= V "src" + 1 ;;
       ASSERT (V "src$b" <=? V "src" + 1 &&? V "src" + 1 + 1 <=? V "src$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "l" ::= BV.bor 32 (V "l") (BV.shl 32 (V "x") 8) ;;
      ("$a" ::= V "src" + 2 ;;
       ASSERT (V "src$b" <=? V "src" + 2 &&? V "src" + 2 + 1 <=? V "src$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "l" ::= BV.bor 32 (V "l") (V "x") ;;
      CALL "to_char" [BV.cast 8 (BV.lshr 32 (V "l") 18)] ;;
      ("$v" ::= G "ret_to_char" ;;
       "$a" ::= V "dst" + 0 ;;
       ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("dst" ::= V "dst" + 1 ;;
       "dst$b" ::= V "dst$b" ;;
       "dst$e" ::= V "dst$e") ;;
      CALL "to_char" [BV.cast 8 (BV.lshr 32 (V "l") 12)] ;;
      ("$v" ::= G "ret_to_char" ;;
       "$a" ::= V "dst" + 0 ;;
       ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("dst" ::= V "dst" + 1 ;;
       "dst$b" ::= V "dst$b" ;;
       "dst$e" ::= V "dst$e") ;;
      CALL "to_char" [BV.cast 8 (BV.lshr 32 (V "l") 6)] ;;
      ("$v" ::= G "ret_to_char" ;;
       "$a" ::= V "dst" + 0 ;;
       ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("dst" ::= V "dst" + 1 ;;
       "dst$b" ::= V "dst$b" ;;
       "dst$e" ::= V "dst$e") ;;
      CALL "to_char" [BV.cast 8 (V "l")] ;;
      ("$v" ::= G "ret_to_char" ;;
       "$a" ::= V "dst" + 0 ;;
       ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("dst" ::= V "dst" + 1 ;;
       "dst$b" ::= V "dst$b" ;;
       "dst$e" ::= V "dst$e") ;;
      "rem" ::= BV.sub 64 (V "rem") 3) (
      ("$a" ::= V "src" + 0 ;;
       ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "l" ::= BV.shl 32 (V "x") 16 ;;
      WHEN (V "rem" ==? 2) (
        ("$a" ::= V "src" + 1 ;;
         ASSERT (V "src$b" <=? V "src" + 1 &&? V "src" + 1 + 1 <=? V "src$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        "l" ::= BV.bor 32 (V "l") (BV.shl 32 (V "x") 8)) ;;
      CALL "to_char" [BV.cast 8 (BV.lshr 32 (V "l") 18)] ;;
      ("$v" ::= G "ret_to_char" ;;
       "$a" ::= V "dst" + 0 ;;
       ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("dst" ::= V "dst" + 1 ;;
       "dst$b" ::= V "dst$b" ;;
       "dst$e" ::= V "dst$e") ;;
      CALL "to_char" [BV.cast 8 (BV.lshr 32 (V "l") 12)] ;;
      ("$v" ::= G "ret_to_char" ;;
       "$a" ::= V "dst" + 0 ;;
       ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("dst" ::= V "dst" + 1 ;;
       "dst$b" ::= V "dst$b" ;;
       "dst$e" ::= V "dst$e") ;;
      IF (V "rem" ==? 1) (
        "c" ::= 61) (
        CALL "to_char" [BV.cast 8 (BV.lshr 32 (V "l") 6)] ;;
        "c" ::= G "ret_to_char") ;;
      ("$v" ::= V "c" ;;
       "$a" ::= V "dst" + 0 ;;
       ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("dst" ::= V "dst" + 1 ;;
       "dst$b" ::= V "dst$b" ;;
       "dst$e" ::= V "dst$e") ;;
      ("$v" ::= 61 ;;
       "$a" ::= V "dst" + 0 ;;
       ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("dst" ::= V "dst" + 1 ;;
       "dst$b" ::= V "dst$b" ;;
       "dst$e" ::= V "dst$e") ;;
      "rem" ::= 0) ;;
    "r" ::= BV.add 64 (V "r") 4 ;;
    "src" ::= V "src" + 3 ;;
    "src$b" ::= V "src$b" ;;
    "src$e" ::= V "src$e") ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "dst" + 0 ;;
   ASSERT (V "dst$b" <=? V "dst" + 0 &&? V "dst" + 0 + 1 <=? V "dst$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  G "ret_enc_block" ::= V "r" ;;
  RET

def to_charBody : Cmd :=
  "a" ::= BV.band 8 (V "a") 63 ;;
  "r" ::= BV.bor 8 (BV.band 8 (BV.cast 8 (BV.cast 8 (BV.sub 64 0 (BV.lshr 64 (BV.band 64 (BV.compl 64 (BV.xor 64 (V "a") 62)) (BV.sub 64 (BV.xor 64 (V "a") 62) 1)) 63)))) 43) (BV.band 8 (BV.compl 8 (BV.cast 8 (BV.cast 8 (BV.sub 64 0 (BV.lshr 64 (BV.band 64 (BV.compl 64 (BV.xor 64 (V "a") 62)) (BV.sub 64 (BV.xor 64 (V "a") 62) 1)) 63))))) 47) ;;
  CALL "lt_b" [V "a", 62] ;;
  "r" ::= BV.bor 8 (BV.band 8 (BV.cast 8 (G "ret_lt_b")) (BV.cast 8 (V "a" - 52 + 48))) (BV.band 8 (BV.compl 8 (BV.cast 8 (G "ret_lt_b"))) (V "r")) ;;
  CALL "lt_b" [V "a", 52] ;;
  "r" ::= BV.bor 8 (BV.band 8 (BV.cast 8 (G "ret_lt_b")) (BV.cast 8 (V "a" - 26 + 97))) (BV.band 8 (BV.compl 8 (BV.cast 8 (G "ret_lt_b"))) (V "r")) ;;
  CALL "lt_b" [V "a", 26] ;;
  "r" ::= BV.bor 8 (BV.band 8 (BV.cast 8 (G "ret_lt_b")) (BV.cast 8 (V "a" + 65))) (BV.band 8 (BV.compl 8 (BV.cast 8 (G "ret_lt_b"))) (V "r")) ;;
  G "ret_to_char" ::= V "r" ;;
  RET

def lt_bBody : Cmd :=
  G "ret_lt_b" ::= BV.cast 8 (BV.sub 64 0 (BV.lshr 64 (BV.sub 64 (V "a") (V "b")) 63)) ;;
  RET

/-- The first input byte sets a chunk size, `% 64 + 1`; the rest is fed in chunks
to the streaming encoder (the library code, context in a 56-byte heap
object) into one heap buffer of `65 (m / 48 + 2)` bytes, `m` the length of
the rest, each chunk's output after the previous ones. Each output length is
logged; then the encoder is finished. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_enc_init" : GVar), ("ret_enc_update" : GVar), ("ret_enc_final" : GVar), ("ret_enc_block" : GVar), ("ret_to_char" : GVar), ("ret_lt_b" : GVar), ("h_nl" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar), ("h_stage" : GVar), ("h_tot" : GVar), ("h_x" : GVar), ("h_x$b" : GVar), ("h_x$e" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar), ("h_olp" : GVar), ("h_olp$b" : GVar), ("h_olp$e" : GVar)]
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
    (("main", proc [] ["ck", "m", "off", "k", "x", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("enc_init", proc ["x", "x$b", "x$e"] ["$a", "$v"] enc_initBody) : PName × Proc),
    (("enc_update", proc ["x", "x$b", "x$e", "out", "out$b", "out$e", "ol", "ol$b", "ol$e", "src", "src$b", "src$e", "n"] ["q", "q$b", "q$e", "tot", "u", "need", "e", "$a", "$v"] enc_updateBody) : PName × Proc),
    (("enc_final", proc ["x", "x$b", "x$e", "out", "out$b", "out$e", "ol", "ol$b", "ol$e"] ["q", "q$b", "q$e", "u", "e", "$a", "$v"] enc_finalBody) : PName × Proc),
    (("enc_block", proc ["dst", "dst$b", "dst$e", "src", "src$b", "src$e", "n"] ["rem", "r", "l", "x", "c", "$a", "$v"] enc_blockBody) : PName × Proc),
    (("to_char", proc ["a"] ["r", "$a", "$v"] to_charBody) : PName × Proc),
    (("lt_b", proc ["a", "b"] ["$a", "$v"] lt_bBody) : PName × Proc)]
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
  1 + 3 * σ.gv "$n" + 4096 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T863
