/-
  memsafe benchmark `memsafe_436`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T436Wf.lean`.

  SPDX-License-Identifier: Apache-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T436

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
  IF (G "$n" ==? 0) (
    G "h_stage" ::= 0) (
    (CALL "malloc" [16] ;;
     G "h_t" ::= G "ret_malloc" + 0 ;;
     G "h_t$b" ::= G "ret_malloc$b" ;;
     G "h_t$e" ::= G "ret_malloc$e") ;;
    (G "h_p" ::= G "$in" + 1 ;;
     G "h_p$b" ::= G "$in$b" ;;
     G "h_p$e" ::= G "$in$e") ;;
    (("$v" ::= G "h_p" ;;
      "$a" ::= G "h_t" + 0 ;;
      ASSERT (G "h_t$b" <=? G "h_t" + 0 &&? G "h_t" + 0 + 8 <=? G "h_t$e") ;;
      "mbase"⟦V "$a"⟧ ::= G "h_p$b" ;;
      "mend"⟦V "$a"⟧ ::= G "h_p$e" ;;
      "mem"⟦V "$a"⟧ ::= V "$v" ;;
      "mem"⟦V "$a" + 1⟧ ::= 0 ;;
      "mem"⟦V "$a" + 2⟧ ::= 0 ;;
      "mem"⟦V "$a" + 3⟧ ::= 0 ;;
      "mem"⟦V "$a" + 4⟧ ::= 0 ;;
      "mem"⟦V "$a" + 5⟧ ::= 0 ;;
      "mem"⟦V "$a" + 6⟧ ::= 0 ;;
      "mem"⟦V "$a" + 7⟧ ::= 0 ;;
      SKIP) ;;
     "$v" ::= G "$n" - 1 ;;
     "$a" ::= G "h_t" + 8 ;;
     ASSERT (G "h_t$b" <=? G "h_t" + 8 &&? G "h_t" + 8 + 8 <=? G "h_t$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    (CALL "malloc" [56] ;;
     G "h_tm" ::= G "ret_malloc" + 0 ;;
     G "h_tm$b" ::= G "ret_malloc$b" ;;
     G "h_tm$e" ::= G "ret_malloc$e") ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "m" ::= A "mem" (V "$a") + 256 * 0) ;;
    "gen" ::= V "m" % 2 ;;
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "m" ::= A "mem" (V "$a") + 256 * 0) ;;
    "allow" ::= V "m" / 2 % 2 ;;
    IF (V "allow" !=? 0) (
      G "h_stage" ::= 1 ;;
      IF (V "gen" !=? 0) (
        CALL "parse_long" [G "h_t" + 0, G "h_t$b", G "h_t$e", 0, 0, 0, 1] ;;
        G "h_r" ::= G "ret_parse_long") (
        CALL "parse_short" [G "h_t" + 0, G "h_t$b", G "h_t$e", 0, 0, 0, 1] ;;
        G "h_r" ::= G "ret_parse_short")) (
      G "h_stage" ::= 2 ;;
      IF (V "gen" !=? 0) (
        CALL "parse_long" [G "h_t" + 0, G "h_t$b", G "h_t$e", G "h_tm" + 0, G "h_tm$b", G "h_tm$e", 0] ;;
        G "h_r" ::= G "ret_parse_long") (
        CALL "parse_short" [G "h_t" + 0, G "h_t$b", G "h_t$e", G "h_tm" + 0, G "h_tm$b", G "h_tm$e", 0] ;;
        G "h_r" ::= G "ret_parse_short")))

def parse_longBody : Cmd :=
  CALL "parse_stamp" [V "s" + 0, V "s$b", V "s$e", 1, V "allow", V "tm" + 0, V "tm$b", V "tm$e"] ;;
  G "ret_parse_long" ::= G "ret_parse_stamp" ;;
  RET

def parse_shortBody : Cmd :=
  CALL "parse_stamp" [V "s" + 0, V "s$b", V "s$e", 0, V "allow", V "tm" + 0, V "tm$b", V "tm$e"] ;;
  G "ret_parse_short" ::= G "ret_parse_stamp" ;;
  RET

def parse_stampBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [4] ;;
    "mo" ::= G "ret_alloca" + 0 ;;
    "mo$b" ::= G "ret_alloca$b" ;;
    "mo$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "dy" ::= G "ret_alloca" + 0 ;;
    "dy$b" ::= G "ret_alloca$b" ;;
    "dy$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "hr" ::= G "ret_alloca" + 0 ;;
    "hr$b" ::= G "ret_alloca$b" ;;
    "hr$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "mi" ::= G "ret_alloca" + 0 ;;
    "mi$b" ::= G "ret_alloca$b" ;;
    "mi$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "se" ::= G "ret_alloca" + 0 ;;
    "se$b" ::= G "ret_alloca$b" ;;
    "se$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "tmp" ::= G "ret_alloca" + 0 ;;
    "tmp$b" ::= G "ret_alloca$b" ;;
    "tmp$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [16] ;;
    "cp" ::= G "ret_alloca" + 0 ;;
    "cp$b" ::= G "ret_alloca$b" ;;
    "cp$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "cp" + 0, V "cp$b", V "cp$e", V "s" + 0, V "s$b", V "s$e", 16] ;;
   (CALL "alloca" [1] ;;
    "tz" ::= G "ret_alloca" + 0 ;;
    "tz$b" ::= G "ret_alloca$b" ;;
    "tz$e" ::= G "ret_alloca$e") ;;
   IF (V "gen" !=? 0) (
     (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "tmp" + 0, V "tmp$b", V "tmp$e"] ;;
      WHEN (G "ret_two_digits" ==? 0) (
        G "ret_parse_stamp" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     ("$a" ::= V "tmp" + 0 ;;
      ASSERT (V "tmp$b" <=? V "tmp" + 0 &&? V "tmp" + 0 + 4 <=? V "tmp$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
     "yr" ::= V "x" * 100 ;;
     (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "tmp" + 0, V "tmp$b", V "tmp$e"] ;;
      WHEN (G "ret_two_digits" ==? 0) (
        G "ret_parse_stamp" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     ("$a" ::= V "tmp" + 0 ;;
      ASSERT (V "tmp$b" <=? V "tmp" + 0 &&? V "tmp" + 0 + 4 <=? V "tmp$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
     "yr" ::= V "yr" + V "x") (
     "yr" ::= 1900 ;;
     (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "tmp" + 0, V "tmp$b", V "tmp$e"] ;;
      WHEN (G "ret_two_digits" ==? 0) (
        G "ret_parse_stamp" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     ("$a" ::= V "tmp" + 0 ;;
      ASSERT (V "tmp$b" <=? V "tmp" + 0 &&? V "tmp" + 0 + 4 <=? V "tmp$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
     "yr" ::= V "yr" + V "x" ;;
     WHEN (V "yr" <? 1950) ("yr" ::= V "yr" + 100) ;;
     WHEN (V "yr" >=? 2050) (
       G "ret_parse_stamp" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "mo" + 0, V "mo$b", V "mo$e"] ;;
    WHEN (G "ret_two_digits" ==? 0) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   (("$a" ::= V "mo" + 0 ;;
     ASSERT (V "mo$b" <=? V "mo" + 0 &&? V "mo" + 0 + 4 <=? V "mo$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
    WHEN (V "x" <? 1) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   (("$a" ::= V "mo" + 0 ;;
     ASSERT (V "mo$b" <=? V "mo" + 0 &&? V "mo" + 0 + 4 <=? V "mo$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
    WHEN (V "x" >? 12) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "dy" + 0, V "dy$b", V "dy$e"] ;;
    WHEN (G "ret_two_digits" ==? 0) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "mo" + 0 ;;
    ASSERT (V "mo$b" <=? V "mo" + 0 &&? V "mo" + 0 + 4 <=? V "mo$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "a" >=? 2147483648) ("a" ::= V "a" - 4294967296) ;;
   ("$a" ::= V "dy" + 0 ;;
    ASSERT (V "dy$b" <=? V "dy" + 0 &&? V "dy" + 0 + 4 <=? V "dy$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "b" >=? 2147483648) ("b" ::= V "b" - 4294967296) ;;
   CALL "valid_day" [V "yr", V "a", V "b"] ;;
   WHEN (G "ret_valid_day" ==? 0) (
     G "ret_parse_stamp" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "hr" + 0, V "hr$b", V "hr$e"] ;;
    WHEN (G "ret_two_digits" ==? 0) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   (("$a" ::= V "hr" + 0 ;;
     ASSERT (V "hr$b" <=? V "hr" + 0 &&? V "hr" + 0 + 4 <=? V "hr$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
    WHEN (V "x" >? 23) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "mi" + 0, V "mi$b", V "mi$e"] ;;
    WHEN (G "ret_two_digits" ==? 0) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   (("$a" ::= V "mi" + 0 ;;
     ASSERT (V "mi$b" <=? V "mi" + 0 &&? V "mi" + 0 + 4 <=? V "mi$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
    WHEN (V "x" >? 59) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "se" + 0, V "se$b", V "se$e"] ;;
    WHEN (G "ret_two_digits" ==? 0) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   (("$a" ::= V "se" + 0 ;;
     ASSERT (V "se$b" <=? V "se" + 0 &&? V "se" + 0 + 4 <=? V "se$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
    WHEN (V "x" >? 59) (
      G "ret_parse_stamp" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   CALL "take_u8" [V "cp" + 0, V "cp$b", V "cp$e", V "tz" + 0, V "tz$b", V "tz$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_parse_stamp" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "sign" ::= 0 ;;
   ("$a" ::= V "tz" + 0 ;;
    ASSERT (V "tz$b" <=? V "tz" + 0 &&? V "tz" + 0 + 1 <=? V "tz$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (V "x" ==? 90) (
     SKIP) (
     IF (V "x" ==? 43) (
       "sign" ::= -1) (
       IF (V "x" ==? 45) (
         "sign" ::= 1) (
         G "ret_parse_stamp" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET))) ;;
   "off" ::= 0 ;;
   WHEN (V "sign" !=? 0) (
     WHEN (V "allow" ==? 0) (
       G "ret_parse_stamp" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     (CALL "alloca" [4] ;;
      "oh" ::= G "ret_alloca" + 0 ;;
      "oh$b" ::= G "ret_alloca$b" ;;
      "oh$e" ::= G "ret_alloca$e") ;;
     (CALL "alloca" [4] ;;
      "om" ::= G "ret_alloca" + 0 ;;
      "om$b" ::= G "ret_alloca$b" ;;
      "om$e" ::= G "ret_alloca$e") ;;
     (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "oh" + 0, V "oh$b", V "oh$e"] ;;
      WHEN (G "ret_two_digits" ==? 0) (
        G "ret_parse_stamp" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     (("$a" ::= V "oh" + 0 ;;
       ASSERT (V "oh$b" <=? V "oh" + 0 &&? V "oh" + 0 + 4 <=? V "oh$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
      WHEN (V "x" >? 23) (
        G "ret_parse_stamp" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     (CALL "two_digits" [V "cp" + 0, V "cp$b", V "cp$e", V "om" + 0, V "om$b", V "om$e"] ;;
      WHEN (G "ret_two_digits" ==? 0) (
        G "ret_parse_stamp" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     (("$a" ::= V "om" + 0 ;;
       ASSERT (V "om$b" <=? V "om" + 0 &&? V "om" + 0 + 4 <=? V "om$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
      WHEN (V "x" >? 59) (
        G "ret_parse_stamp" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     ("$a" ::= V "oh" + 0 ;;
      ASSERT (V "oh$b" <=? V "oh" + 0 &&? V "oh" + 0 + 4 <=? V "oh$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "a" >=? 2147483648) ("a" ::= V "a" - 4294967296) ;;
     ("$a" ::= V "om" + 0 ;;
      ASSERT (V "om$b" <=? V "om" + 0 &&? V "om" + 0 + 4 <=? V "om$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "b" >=? 2147483648) ("b" ::= V "b" - 4294967296) ;;
     "off" ::= V "sign" * (V "a" * 3600 + V "b" * 60)) ;;
   ("$a" ::= V "cp" + 8 ;;
    ASSERT (V "cp$b" <=? V "cp" + 8 &&? V "cp" + 8 + 8 <=? V "cp$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "l" !=? 0) (
     G "ret_parse_stamp" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "tm" !=? 0) (
     ("$v" ::= V "yr" - 1900 ;;
      "$a" ::= V "tm" + 20 ;;
      ASSERT (V "tm$b" <=? V "tm" + 20 &&? V "tm" + 20 + 4 <=? V "tm$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$a" ::= V "mo" + 0 ;;
      ASSERT (V "mo$b" <=? V "mo" + 0 &&? V "mo" + 0 + 4 <=? V "mo$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     WHEN (V "x" >=? 2147483648) ("x" ::= V "x" - 4294967296) ;;
     ("$v" ::= V "x" - 1 ;;
      "$a" ::= V "tm" + 16 ;;
      ASSERT (V "tm$b" <=? V "tm" + 16 &&? V "tm" + 16 + 4 <=? V "tm$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$a" ::= V "dy" + 0 ;;
      ASSERT (V "dy$b" <=? V "dy" + 0 &&? V "dy" + 0 + 4 <=? V "dy$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "tm" + 12 ;;
      ASSERT (V "tm$b" <=? V "tm" + 12 &&? V "tm" + 12 + 4 <=? V "tm$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$a" ::= V "hr" + 0 ;;
      ASSERT (V "hr$b" <=? V "hr" + 0 &&? V "hr" + 0 + 4 <=? V "hr$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "tm" + 8 ;;
      ASSERT (V "tm$b" <=? V "tm" + 8 &&? V "tm" + 8 + 4 <=? V "tm$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$a" ::= V "mi" + 0 ;;
      ASSERT (V "mi$b" <=? V "mi" + 0 &&? V "mi" + 0 + 4 <=? V "mi$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "tm" + 4 ;;
      ASSERT (V "tm$b" <=? V "tm" + 4 &&? V "tm" + 4 + 4 <=? V "tm$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     ("$a" ::= V "se" + 0 ;;
      ASSERT (V "se$b" <=? V "se" + 0 &&? V "se" + 0 + 4 <=? V "se$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     ("$v" ::= V "x" ;;
      "$a" ::= V "tm" + 0 ;;
      ASSERT (V "tm$b" <=? V "tm" + 0 &&? V "tm" + 0 + 4 <=? V "tm$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     WHEN (V "off" !=? 0) STOP) ;;
   G "ret_parse_stamp" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def two_digitsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [1] ;;
    "fp" ::= G "ret_alloca" + 0 ;;
    "fp$b" ::= G "ret_alloca$b" ;;
    "fp$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [1] ;;
    "sp2" ::= G "ret_alloca" + 0 ;;
    "sp2$b" ::= G "ret_alloca$b" ;;
    "sp2$e" ::= G "ret_alloca$e") ;;
   CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "fp" + 0, V "fp$b", V "fp$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_two_digits" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "fp" + 0 ;;
    ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 1 <=? V "fp$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   CALL "is_dec" [V "a"] ;;
   WHEN (G "ret_is_dec" ==? 0) (
     G "ret_two_digits" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "sp2" + 0, V "sp2$b", V "sp2$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_two_digits" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "sp2" + 0 ;;
    ASSERT (V "sp2$b" <=? V "sp2" + 0 &&? V "sp2" + 0 + 1 <=? V "sp2$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   CALL "is_dec" [V "b"] ;;
   WHEN (G "ret_is_dec" ==? 0) (
     G "ret_two_digits" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "fp" + 0 ;;
    ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 1 <=? V "fp$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$a" ::= V "sp2" + 0 ;;
    ASSERT (V "sp2$b" <=? V "sp2" + 0 &&? V "sp2" + 0 + 1 <=? V "sp2$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$v" ::= (V "a" - 48) * 10 + (V "b" - 48) ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_two_digits" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def valid_dayBody : Cmd :=
  WHEN (V "day" <? 1) (
    G "ret_valid_day" ::= 0 ;;
    RET) ;;
  IF (V "mon" ==? 1 ||? V "mon" ==? 3 ||? V "mon" ==? 5 ||? V "mon" ==? 7 ||? V "mon" ==? 8 ||? V "mon" ==? 10 ||? V "mon" ==? 12) (
    IF (V "day" <=? 31) (
      G "ret_valid_day" ::= 1 ;;
      RET) (
      G "ret_valid_day" ::= 0 ;;
      RET)) (
    IF (V "mon" ==? 4 ||? V "mon" ==? 6 ||? V "mon" ==? 9 ||? V "mon" ==? 11) (
      IF (V "day" <=? 30) (
        G "ret_valid_day" ::= 1 ;;
        RET) (
        G "ret_valid_day" ::= 0 ;;
        RET)) (
      IF (V "mon" ==? 2) (
        IF (V "yr" % 4 ==? 0 &&? V "yr" % 100 !=? 0 ||? V "yr" % 400 ==? 0) (
          IF (V "day" <=? 29) (
            G "ret_valid_day" ::= 1 ;;
            RET) (
            G "ret_valid_day" ::= 0 ;;
            RET)) (
          IF (V "day" <=? 28) (
            G "ret_valid_day" ::= 1 ;;
            RET) (
            G "ret_valid_day" ::= 0 ;;
            RET))) (
        G "ret_valid_day" ::= 0 ;;
        RET)))

def take_u8Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "take_n" [V "s" + 0, V "s$b", V "s$e", V "pp" + 0, V "pp$b", V "pp$e", 1] ;;
   WHEN (G "ret_take_n" ==? 0) (
     G "ret_take_u8" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "d" + 0 ;;
    ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$v" ::= V "c" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   G "ret_take_u8" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def is_decBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57) (
    G "ret_is_dec" ::= 1 ;;
    RET) (
    G "ret_is_dec" ::= 0 ;;
    RET)

def take_nBody : Cmd :=
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "l" <? V "n") (
    G "ret_take_n" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "d" ;;
   "$a" ::= V "pp" + 0 ;;
   ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
   "mend"⟦V "$a"⟧ ::= V "d$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  ("d" ::= V "d" + V "n" ;;
   "d$b" ::= V "d$b" ;;
   "d$e" ::= V "d$e") ;;
  ("$v" ::= V "d" ;;
   "$a" ::= V "s" + 0 ;;
   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "d$b" ;;
   "mend"⟦V "$a"⟧ ::= V "d$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.sub 64 (V "l") (V "n") ;;
   "$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_take_n" ::= 1 ;;
  RET

/-- The first input byte selects the mode, a view over the rest holds a date and time as decimal text: `YYMMDDhhmmss`
(two-digit yr, 1950 to 2049) or `YYYYMMDDhhmmss`, then `Z`, or a sign and
`hhmm` when an offset is allowed. Bit 0 of the mode selects the four-digit
yr; bit 1 allows an offset, and then no output record is passed; otherwise
the fields go to a heap record of 56 bytes (32-bit signed fields: seconds at
0, minutes 4, hours 8, day 12, mon 16 from 0, years since 1900 at 20).

`int` arithmetic is plain (the values are small). The adjustment of the record
by an offset is not part of this unit; the harness never asks for it (an
offset is allowed only without a record), so that call stops the path. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_parse_long" : GVar), ("ret_parse_short" : GVar), ("ret_parse_stamp" : GVar), ("ret_two_digits" : GVar), ("ret_valid_day" : GVar), ("ret_take_u8" : GVar), ("ret_is_dec" : GVar), ("ret_take_n" : GVar), ("h_stage" : GVar), ("h_r" : GVar), ("h_t" : GVar), ("h_t$b" : GVar), ("h_t$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("h_tm" : GVar), ("h_tm$b" : GVar), ("h_tm$e" : GVar)]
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
    (("main", proc [] ["m", "gen", "allow", "$a", "$v"] mainBody) : PName × Proc),
    (("parse_long", proc ["s", "s$b", "s$e", "tm", "tm$b", "tm$e", "allow"] ["$a", "$v"] parse_longBody) : PName × Proc),
    (("parse_short", proc ["s", "s$b", "s$e", "tm", "tm$b", "tm$e", "allow"] ["$a", "$v"] parse_shortBody) : PName × Proc),
    (("parse_stamp", proc ["s", "s$b", "s$e", "gen", "allow", "tm", "tm$b", "tm$e"] [("cp" : Var), ("cp$b" : Var), ("cp$e" : Var), ("tmp" : Var), ("tmp$b" : Var), ("tmp$e" : Var), ("mo" : Var), ("mo$b" : Var), ("mo$e" : Var), ("dy" : Var), ("dy$b" : Var), ("dy$e" : Var), ("hr" : Var), ("hr$b" : Var), ("hr$e" : Var), ("mi" : Var), ("mi$b" : Var), ("mi$e" : Var), ("se" : Var), ("se$b" : Var), ("se$e" : Var), ("tz" : Var), ("tz$b" : Var), ("tz$e" : Var), ("oh" : Var), ("oh$b" : Var), ("oh$e" : Var), ("om" : Var), ("om$b" : Var), ("om$e" : Var), ("yr" : Var), ("x" : Var), ("sign" : Var), ("off" : Var), ("l" : Var), ("a" : Var), ("b" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] parse_stampBody) : PName × Proc),
    (("two_digits", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["fp", "fp$b", "fp$e", "sp2", "sp2$b", "sp2$e", "a", "b", "$a", "$v", "$sp"] two_digitsBody) : PName × Proc),
    (("valid_day", proc ["yr", "mon", "day"] ["$a", "$v"] valid_dayBody) : PName × Proc),
    (("take_u8", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["pp", "pp$b", "pp$e", "d", "d$b", "d$e", "c", "$a", "$v", "$sp"] take_u8Body) : PName × Proc),
    (("is_dec", proc ["c"] ["$a", "$v"] is_decBody) : PName × Proc),
    (("take_n", proc ["s", "s$b", "s$e", "pp", "pp$b", "pp$e", "n"] ["d", "d$b", "d$e", "l", "$a", "$v"] take_nBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T436
