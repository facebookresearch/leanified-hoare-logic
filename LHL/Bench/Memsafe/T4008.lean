/-
  memsafe benchmark `memsafe_4008`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T4008Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T4008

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
   CALL "alloca" [4] ;;
   (G "h_a" ::= G "ret_alloca" + 0 ;;
    G "h_a$b" ::= G "ret_alloca$b" ;;
    G "h_a$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "h_a" + 0 ;;
    ASSERT (G "h_a$b" <=? G "h_a" + 0 &&? G "h_a" + 0 + 4 <=? G "h_a$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "alloca" [8] ;;
   (G "h_b" ::= G "ret_alloca" + 0 ;;
    G "h_b$b" ::= G "ret_alloca$b" ;;
    G "h_b$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= G "h_b" + 0 ;;
    ASSERT (G "h_b$b" <=? G "h_b" + 0 &&? G "h_b" + 0 + 8 <=? G "h_b$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "num_scan" [G "$in" + 0, G "$in$b", G "$in$e", G "$n", G "h_a" + 0, G "h_a$b", G "h_a$e", G "h_b" + 0, G "h_b$b", G "h_b$e"] ;;
   G "h_r" ::= G "ret_num_scan" ;;
   (("$a" ::= G "h_a" + 0 ;;
     ASSERT (G "h_a$b" <=? G "h_a" + 0 &&? G "h_a" + 0 + 4 <=? G "h_a$e") ;;
     G "h_t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    WHEN (G "h_t" >=? 2147483648) (G "h_t" ::= G "h_t" - 4294967296)) ;;
   ("$a" ::= G "h_b" + 0 ;;
    ASSERT (G "h_b$b" <=? G "h_b" + 0 &&? G "h_b" + 0 + 8 <=? G "h_b$e") ;;
    G "h_u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   CALL "num_whole" [G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
   G "h_r2" ::= G "ret_num_whole") ;;
  G "stk_top" ::= V "$sp"

def num_scanBody : Cmd :=
  (("$a" ::= V "stp" + 0 ;;
    ASSERT (V "stp$b" <=? V "stp" + 0 &&? V "stp" + 0 + 4 <=? V "stp$e") ;;
    "st" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "st" >=? 2147483648) ("st" ::= V "st" - 4294967296)) ;;
  ("$a" ::= V "wp" + 0 ;;
   ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
   "i" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "i" <? V "size") (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? 43) (
      "ty" ::= 4) (
      IF (V "x" ==? 45) (
        "ty" ::= 4 + 128) (
        IF (V "x" ==? 46) (
          "ty" ::= 16) (
          IF (V "x" ==? 48) (
            "ty" ::= 8) (
            IF (V "x" >=? 49 &&? V "x" <=? 57) (
              "ty" ::= 8 + 256) (
              IF (V "x" ==? 69 ||? V "x" ==? 101) ("ty" ::= 32) ("go" ::= 0)))))) ;;
    WHEN (V "go" ==? 1) (
      "k" ::= BV.band 32 (V "st") 3 + BV.band 32 (V "ty") 60 ;;
      IF (V "k" ==? 4) (
        IF (BV.band 32 (V "st") 60 !=? 0) (
          "go" ::= 0) (
          "st" ::= BV.bor 32 (V "st") (V "ty"))) (
        IF (V "k" ==? 16) (
          IF (BV.band 32 (V "st") 16 !=? 0) (
            "go" ::= 0) (
            IF (BV.band 32 (V "st") 8 !=? 0) (
              "st" ::= BV.bor 32 (V "st") (V "ty")) (
              "st" ::= BV.bor 32 (BV.bor 32 1 (V "ty")) (BV.band 32 (V "st") 448)))) (
          IF (V "k" ==? 8) (
            WHEN (BV.band 32 (V "st") 16 !=? 0) (
              "st" ::= BV.bor 32 17 (BV.band 32 (V "st") 448)) ;;
            "st" ::= BV.bor 32 (V "st") (BV.bor 32 (V "ty") 64)) (
            IF (V "k" ==? 32) (
              IF (BV.band 32 (V "st") 8 ==? 0) (
                "go" ::= 0) (
                "st" ::= BV.bor 32 2 (BV.band 32 (V "st") 448))) (
              IF (V "k" ==? 9) (
                "st" ::= BV.bor 32 (V "st") (BV.bor 32 (V "ty") 64)) (
                IF (V "k" ==? 33) (
                  IF (BV.band 32 (V "st") 8 ==? 0) (
                    "go" ::= 0) (
                    "st" ::= BV.bor 32 2 (BV.band 32 (V "st") 448))) (
                  IF (V "k" ==? 6) (
                    IF (BV.band 32 (V "st") 60 !=? 0) (
                      "go" ::= 0) (
                      "st" ::= BV.bor 32 (V "st") 4)) (
                    IF (V "k" ==? 10) ("st" ::= BV.bor 32 (V "st") 72) ("go" ::= 0)))))))) ;;
      WHEN (V "go" ==? 1) ("i" ::= V "i" + 1))) ;;
  ("$v" ::= V "st" ;;
   "$a" ::= V "stp" + 0 ;;
   ASSERT (V "stp$b" <=? V "stp" + 0 &&? V "stp" + 0 + 4 <=? V "stp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "i" ;;
   "$a" ::= V "wp" + 0 ;;
   ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  IF (BV.band 32 (V "st") 8 !=? 0) (
    G "ret_num_scan" ::= 1 ;;
    RET) (
    G "ret_num_scan" ::= 0 ;;
    RET)

def num_wholeBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("stp" ::= G "ret_alloca" + 0 ;;
    "stp$b" ::= G "ret_alloca$b" ;;
    "stp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "stp" + 0 ;;
    ASSERT (V "stp$b" <=? V "stp" + 0 &&? V "stp" + 0 + 4 <=? V "stp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   CALL "alloca" [8] ;;
   ("wp" ::= G "ret_alloca" + 0 ;;
    "wp$b" ::= G "ret_alloca$b" ;;
    "wp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "wp" + 0 ;;
    ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   CALL "num_scan" [V "s" + 0, V "s$b", V "s$e", V "size", V "stp" + 0, V "stp$b", V "stp$e", V "wp" + 0, V "wp$b", V "wp$e"] ;;
   WHEN (G "ret_num_scan" !=? 0) (
     ("$a" ::= V "wp" + 0 ;;
      ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
      "ci" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "x" ::= 1 ;;
     WHEN (V "ci" !=? V "size") (
       ("$a" ::= V "wp" + 0 ;;
        ASSERT (V "wp$b" <=? V "wp" + 0 &&? V "wp" + 0 + 8 <=? V "wp$e") ;;
        "ci" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       "$a" ::= V "s" + V "ci" ;;
       ASSERT (V "s$b" <=? V "s" + V "ci" &&? V "s" + V "ci" + 1 <=? V "s$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "x" ==? 0 ||? V "ci" ==? V "size") (
       (("$a" ::= V "stp" + 0 ;;
         ASSERT (V "stp$b" <=? V "stp" + 0 &&? V "stp" + 0 + 4 <=? V "stp$e") ;;
         "st" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHEN (V "st" >=? 2147483648) ("st" ::= V "st" - 4294967296)) ;;
       G "ret_num_whole" ::= V "st" ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   G "ret_num_whole" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- Scanning a decimal floating-point number in text (`num_scan`), resumable
through a state word and a position, and checking that a whole string is one
(`num_whole`). The state word: bits 0-1 the part (0 integer, 1 fraction, 2
exponent); seen in the current part: 4 a sign, 8 a digit, 16 a point, 32 an
exponent mark; sticky: 64 a valid prefix, 128 negative, 256 nonzero. The
harness: the whole input as the text, the state and position (local objects)
starting at 0, one call of each routine. Printed: the first result, the
state, the position, the second result. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_num_scan" : GVar), ("ret_num_whole" : GVar), ("h_r" : GVar), ("h_r2" : GVar), ("h_t" : GVar), ("h_u" : GVar), ("h_a" : GVar), ("h_a$b" : GVar), ("h_a$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar)]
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
    ("main", proc [] ["$a", "$v", "$sp"] mainBody),
    ("num_scan", proc ["s", "s$b", "s$e", "size", "stp", "stp$b", "stp$e", "wp", "wp$b", "wp$e"] ["st", "i", "x", "ty", "go", "k", "$a", "$v"] num_scanBody),
    ("num_whole", proc ["s", "s$b", "s$e", "size"] ["stp", "stp$b", "stp$e", "wp", "wp$b", "wp$e", "ci", "x", "st", "$a", "$v", "$sp"] num_wholeBody)]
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

end LHL.Bench.Memsafe.T4008
