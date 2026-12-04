/-
  memsafe benchmark `memsafe_1761`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T1761Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause AND NCSA
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T1761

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
  (CALL "malloc" [16384] ;;
   (G "h_log" ::= G "ret_malloc" + 0 ;;
    G "h_log$b" ::= G "ret_malloc$b" ;;
    G "h_log$e" ::= G "ret_malloc$e") ;;
   G "h_nl" ::= 0) ;;
  G "h_p" ::= 0 ;;
  CALL "malloc" [960] ;;
  (G "h_r" ::= G "ret_malloc" + 0 ;;
   G "h_r$b" ::= G "ret_malloc$b" ;;
   G "h_r$e" ::= G "ret_malloc$e") ;;
  CALL "rec_reset" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
  WHILE (G "h_p" + 1 <? G "$n") (
    ("$a" ::= G "$in" + G "h_p" ;;
     ASSERT (G "$in$b" <=? G "$in" + G "h_p" &&? G "$in" + G "h_p" + 1 <=? G "$in$e") ;;
     G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$a" ::= G "$in" + (G "h_p" + 1) ;;
     ASSERT (G "$in$b" <=? G "$in" + (G "h_p" + 1) &&? G "$in" + (G "h_p" + 1) + 1 <=? G "$in$e") ;;
     G "h_a" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_p" ::= G "h_p" + 2 ;;
    G "h_c" ::= G "h_c" % 8 ;;
    ("$a" ::= G "h_r" + 4 ;;
     ASSERT (G "h_r$b" <=? G "h_r" + 4 &&? G "h_r" + 4 + 1 <=? G "h_r$e") ;;
     G "h_n" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (G "h_c" ==? 0) (
      WHEN (G "h_n" <? 46) (CALL "emit_r" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_a"])) (
      IF (G "h_c" ==? 1) (
        WHEN (G "h_n" <? 46) (
          CALL "emit_k" [G "h_r" + 0, G "h_r$b", G "h_r$e", (G "h_a" - 128) * 100000])) (
        IF (G "h_c" ==? 2) (
          WHEN (G "h_n" <? 46) (
            CALL "spare_r" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_a"] ;;
            (G "h_q1" ::= G "ret_spare_r" + 0 ;;
             G "h_q1$b" ::= G "ret_spare_r$b" ;;
             G "h_q1$e" ::= G "ret_spare_r$e") ;;
            ("$a" ::= G "h_r" + 4 ;;
             ASSERT (G "h_r$b" <=? G "h_r" + 4 &&? G "h_r" + 4 + 1 <=? G "h_r$e") ;;
             G "h_n" ::= A "mem" (V "$a") + 256 * 0) ;;
            CALL "rec_put_at" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_a" % (G "h_n" + 1), G "h_q1" + 0, G "h_q1$b", G "h_q1$e"])) (
          IF (G "h_c" ==? 3) (
            WHEN (G "h_n" <? 46) (
              CALL "spare_k" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_a" - 128] ;;
              (G "h_q1" ::= G "ret_spare_k" + 0 ;;
               G "h_q1$b" ::= G "ret_spare_k$b" ;;
               G "h_q1$e" ::= G "ret_spare_k$e") ;;
              CALL "rec_append" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_q1" + 0, G "h_q1$b", G "h_q1$e"])) (
            IF (G "h_c" ==? 4) (
              CALL "rec_set_code" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_a" * 7] ;;
              CALL "rec_set_pub" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_a"] ;;
              CALL "rec_code" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
              WHEN (G "h_nl" <? 2048) (
                ("$v" ::= BV.cast 64 (G "ret_rec_code") ;;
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
              CALL "rec_pub" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
              WHEN (G "h_nl" <? 2048) (
                ("$v" ::= BV.cast 64 (G "ret_rec_pub") ;;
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
                G "h_nl" ::= G "h_nl" + 1)) (
              IF (G "h_c" ==? 5) (
                CALL "rec_nargs" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
                WHEN (G "ret_rec_nargs" >? 0) (
                  CALL "rec_nargs" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
                  CALL "rec_arg" [G "h_r" + 0, G "h_r$b", G "h_r$e", G "h_a" % G "ret_rec_nargs"] ;;
                  (G "h_q1" ::= G "ret_rec_arg" + 0 ;;
                   G "h_q1$b" ::= G "ret_rec_arg$b" ;;
                   G "h_q1$e" ::= G "ret_rec_arg$e") ;;
                  CALL "arg_used" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
                  WHEN (G "h_nl" <? 2048) (
                    ("$v" ::= BV.cast 64 (G "ret_arg_used") ;;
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
                  CALL "arg_is_r" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
                  WHEN (G "h_nl" <? 2048) (
                    ("$v" ::= BV.cast 64 (G "ret_arg_is_r") ;;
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
                  CALL "arg_is_k" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
                  WHEN (G "h_nl" <? 2048) (
                    ("$v" ::= BV.cast 64 (G "ret_arg_is_k") ;;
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
                  CALL "arg_is_r" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
                  IF (G "ret_arg_is_r" !=? 0) (
                    CALL "arg_r" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
                    WHEN (G "h_nl" <? 2048) (
                      ("$v" ::= BV.cast 64 (G "ret_arg_r") ;;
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
                    CALL "arg_r" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
                    CALL "arg_set_r" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e", G "ret_arg_r" + G "h_a"]) (
                    CALL "arg_k" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
                    WHEN (G "h_nl" <? 2048) (
                      ("$v" ::= BV.cast 64 (G "ret_arg_k") ;;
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
                    CALL "arg_k" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e"] ;;
                    IF (G "ret_arg_k" <? 0) (
                      G "h_t" ::= -(-G "ret_arg_k" / 2)) (
                      G "h_t" ::= G "ret_arg_k" / 2) ;;
                    CALL "arg_set_k" [G "h_q1" + 0, G "h_q1$b", G "h_q1$e", G "h_t" - G "h_a"]))) (
                IF (G "h_c" ==? 6) (
                  IF (G "h_a" % 2 ==? 1) (
                    CALL "rec_empty" [G "h_r" + 0, G "h_r$b", G "h_r$e"]) (
                    CALL "rec_reset" [G "h_r" + 0, G "h_r$b", G "h_r$e"])) (
                  WHEN (G "h_c" ==? 7) (
                    CALL "rec_nargs" [G "h_r" + 0, G "h_r$b", G "h_r$e"] ;;
                    WHEN (G "h_nl" <? 2048) (
                      ("$v" ::= BV.cast 64 (G "ret_rec_nargs") ;;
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
                      G "h_nl" ::= G "h_nl" + 1)))))))))) ;;
  ("$a" ::= G "h_r" + 4 ;;
   ASSERT (G "h_r$b" <=? G "h_r" + 4 &&? G "h_r" + 4 + 1 <=? G "h_r$e") ;;
   G "h_n" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (G "h_nl" <? 2048) (
    ("$v" ::= BV.cast 64 (G "h_n") ;;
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
  G "h_i" ::= 0 ;;
  WHILE (G "h_i" <? G "h_n") (
    ("$a" ::= G "h_r" + (16 + 16 * G "h_i" + 4) ;;
     ASSERT (G "h_r$b" <=? G "h_r" + (16 + 16 * G "h_i" + 4) &&? G "h_r" + (16 + 16 * G "h_i" + 4) + 1 <=? G "h_r$e") ;;
     G "h_k" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (G "h_nl" <? 2048) (
      ("$v" ::= BV.cast 64 (G "h_k") ;;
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
    IF (G "h_k" ==? 1) (
      "$a" ::= G "h_r" + (16 + 16 * G "h_i" + 8) ;;
      ASSERT (G "h_r$b" <=? G "h_r" + (16 + 16 * G "h_i" + 8) &&? G "h_r" + (16 + 16 * G "h_i" + 8) + 4 <=? G "h_r$e") ;;
      G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) (
      ("$a" ::= G "h_r" + (16 + 16 * G "h_i" + 8) ;;
       ASSERT (G "h_r$b" <=? G "h_r" + (16 + 16 * G "h_i" + 8) &&? G "h_r" + (16 + 16 * G "h_i" + 8) + 8 <=? G "h_r$e") ;;
       G "h_v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
      WHEN (G "h_v" >=? 9223372036854775808) (G "h_v" ::= G "h_v" - 18446744073709551616)) ;;
    WHEN (G "h_nl" <? 2048) (
      ("$v" ::= BV.cast 64 (G "h_v") ;;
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
    G "h_i" ::= G "h_i" + 1)

def rec_resetBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + (16 + 4) ;;
   ASSERT (V "r$b" <=? V "r" + (16 + 4) &&? V "r" + (16 + 4) + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + (16 + 8) ;;
   ASSERT (V "r$b" <=? V "r" + (16 + 8) &&? V "r" + (16 + 8) + 8 <=? V "r$e") ;;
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
   "$a" ::= V "r" + 8 ;;
   ASSERT (V "r$b" <=? V "r" + 8 &&? V "r" + 8 + 4 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 0 ;;
   ASSERT (V "r$b" <=? V "r" + 0 &&? V "r" + 0 + 4 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 5 ;;
   ASSERT (V "r$b" <=? V "r" + 5 &&? V "r" + 5 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 6 ;;
   ASSERT (V "r$b" <=? V "r" + 6 &&? V "r" + 6 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 821 ;;
   ASSERT (V "r$b" <=? V "r" + 821 &&? V "r" + 821 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 870 ;;
   ASSERT (V "r$b" <=? V "r" + 870 &&? V "r" + 870 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 871 ;;
   ASSERT (V "r$b" <=? V "r" + 871 &&? V "r" + 871 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 872 ;;
   ASSERT (V "r$b" <=? V "r" + 872 &&? V "r" + 872 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 912 ;;
   ASSERT (V "r$b" <=? V "r" + 912 &&? V "r" + 912 + 4 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "r" + 952 ;;
   ASSERT (V "r$b" <=? V "r" + 952 &&? V "r" + 952 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 48) (
    ("$a" ::= V "r" + 822 ;;
     "$v" ::= 48 ;;
     ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("$v" ::= 255 ;;
     "$a" ::= V "q" + V "i" ;;
     ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "i" ::= V "i" + 1)

def rec_emptyBody : Cmd :=
  "$v" ::= 0 ;;
  "$a" ::= V "r" + 4 ;;
  ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def rec_put_atBody : Cmd :=
  WHEN (V "at" >=? 48) STOP ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "i" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "at" <? V "i") (
    ("$a" ::= V "r" + 16 ;;
     "$v" ::= 768 ;;
     ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("s" ::= V "q" + 16 * (V "i" - 1) ;;
     "s$b" ::= V "q$b" ;;
     "s$e" ::= V "q$e") ;;
    ("$a" ::= V "r" + 16 ;;
     "$v" ::= 768 ;;
     ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
     "q" ::= V "$a" ;;
     "q$b" ::= V "$a" ;;
     "q$e" ::= V "$a" + V "$v") ;;
    ("d" ::= V "q" + 16 * V "i" ;;
     "d$b" ::= V "q$b" ;;
     "d$e" ::= V "q$e") ;;
    (("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
      "w0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     ("$a" ::= V "s" + 8 ;;
      ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
      "w1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     ("$v" ::= V "w0" ;;
      "$a" ::= V "d" + 0 ;;
      ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     "$v" ::= V "w1" ;;
     "$a" ::= V "d" + 8 ;;
     ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 8 <=? V "d$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    "i" ::= V "i" - 1) ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("d" ::= V "q" + 16 * V "at" ;;
   "d$b" ::= V "q$b" ;;
   "d$e" ::= V "q$e") ;;
  (("$a" ::= V "a" + 0 ;;
    ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 8 <=? V "a$e") ;;
    "w0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "a" + 8 ;;
    ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
    "w1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$v" ::= V "w0" ;;
    "$a" ::= V "d" + 0 ;;
    ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   "$v" ::= V "w1" ;;
   "$a" ::= V "d" + 8 ;;
   ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 8 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  "$v" ::= BV.add 8 (V "n") 1 ;;
  "$a" ::= V "r" + 4 ;;
  ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def rec_set_codeBody : Cmd :=
  "$v" ::= V "v" ;;
  "$a" ::= V "r" + 8 ;;
  ASSERT (V "r$b" <=? V "r" + 8 &&? V "r" + 8 + 4 <=? V "r$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def rec_set_pubBody : Cmd :=
  "$v" ::= V "v" ;;
  "$a" ::= V "r" + 0 ;;
  ASSERT (V "r$b" <=? V "r" + 0 &&? V "r" + 0 + 4 <=? V "r$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def rec_codeBody : Cmd :=
  ("$a" ::= V "r" + 8 ;;
   ASSERT (V "r$b" <=? V "r" + 8 &&? V "r" + 8 + 4 <=? V "r$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  G "ret_rec_code" ::= V "v" ;;
  RET

def rec_pubBody : Cmd :=
  ("$a" ::= V "r" + 0 ;;
   ASSERT (V "r$b" <=? V "r" + 0 &&? V "r" + 0 + 4 <=? V "r$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  G "ret_rec_pub" ::= V "v" ;;
  RET

def rec_argBody : Cmd :=
  WHEN (V "i" >=? 48) STOP ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("q" ::= V "q" + 16 * V "i" ;;
   "q$b" ::= V "q$b" ;;
   "q$e" ::= V "q$e") ;;
  (G "ret_rec_arg" ::= V "q" + 0 ;;
   G "ret_rec_arg$b" ::= V "q$b" ;;
   G "ret_rec_arg$e" ::= V "q$e") ;;
  RET

def rec_nargsBody : Cmd :=
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  G "ret_rec_nargs" ::= V "v" ;;
  RET

def rec_appendBody : Cmd :=
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "n" >=? 48) STOP ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("d" ::= V "q" + 16 * V "n" ;;
   "d$b" ::= V "q$b" ;;
   "d$e" ::= V "q$e") ;;
  (("$a" ::= V "a" + 0 ;;
    ASSERT (V "a$b" <=? V "a" + 0 &&? V "a" + 0 + 8 <=? V "a$e") ;;
    "w0" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "a" + 8 ;;
    ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
    "w1" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$v" ::= V "w0" ;;
    "$a" ::= V "d" + 0 ;;
    ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   "$v" ::= V "w1" ;;
   "$a" ::= V "d" + 8 ;;
   ASSERT (V "d$b" <=? V "d" + 8 &&? V "d" + 8 + 8 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  "$v" ::= BV.add 8 (V "n") 1 ;;
  "$a" ::= V "r" + 4 ;;
  ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

def arg_usedBody : Cmd :=
  ("$a" ::= V "a" + 4 ;;
   ASSERT (V "a$b" <=? V "a" + 4 &&? V "a" + 4 + 1 <=? V "a$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "v" !=? 0) (
    G "ret_arg_used" ::= 1 ;;
    RET) (
    G "ret_arg_used" ::= 0 ;;
    RET)

def arg_is_rBody : Cmd :=
  ("$a" ::= V "a" + 4 ;;
   ASSERT (V "a$b" <=? V "a" + 4 &&? V "a" + 4 + 1 <=? V "a$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "v" ==? 1) (
    G "ret_arg_is_r" ::= 1 ;;
    RET) (
    G "ret_arg_is_r" ::= 0 ;;
    RET)

def arg_is_kBody : Cmd :=
  ("$a" ::= V "a" + 4 ;;
   ASSERT (V "a$b" <=? V "a" + 4 &&? V "a" + 4 + 1 <=? V "a$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "v" ==? 2) (
    G "ret_arg_is_k" ::= 1 ;;
    RET) (
    G "ret_arg_is_k" ::= 0 ;;
    RET)

def arg_rBody : Cmd :=
  ("$a" ::= V "a" + 8 ;;
   ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 4 <=? V "a$e") ;;
   "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  G "ret_arg_r" ::= V "v" ;;
  RET

def arg_set_rBody : Cmd :=
  "$v" ::= V "v" ;;
  "$a" ::= V "a" + 8 ;;
  ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 4 <=? V "a$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def arg_kBody : Cmd :=
  (("$a" ::= V "a" + 8 ;;
    ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "v" >=? 9223372036854775808) ("v" ::= V "v" - 18446744073709551616)) ;;
  G "ret_arg_k" ::= V "v" ;;
  RET

def arg_set_kBody : Cmd :=
  "$v" ::= V "v" ;;
  "$a" ::= V "a" + 8 ;;
  ASSERT (V "a$b" <=? V "a" + 8 &&? V "a" + 8 + 8 <=? V "a$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def spare_rBody : Cmd :=
  ("o" ::= V "r" + (16 + 16 * (48 - 1)) ;;
   "o$b" ::= V "r$b" ;;
   "o$e" ::= V "r$e") ;;
  (("$v" ::= 1 ;;
    "$a" ::= V "o" + 0 ;;
    ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= V "o" + 4 ;;
    ASSERT (V "o$b" <=? V "o" + 4 &&? V "o" + 4 + 1 <=? V "o$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   "$v" ::= V "v" ;;
   "$a" ::= V "o" + 8 ;;
   ASSERT (V "o$b" <=? V "o" + 8 &&? V "o" + 8 + 4 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  (G "ret_spare_r" ::= V "o" + 0 ;;
   G "ret_spare_r$b" ::= V "o$b" ;;
   G "ret_spare_r$e" ::= V "o$e") ;;
  RET

def spare_kBody : Cmd :=
  ("o" ::= V "r" + (16 + 16 * (48 - 1)) ;;
   "o$b" ::= V "r$b" ;;
   "o$e" ::= V "r$e") ;;
  (("$v" ::= 2 ;;
    "$a" ::= V "o" + 0 ;;
    ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 2 ;;
    "$a" ::= V "o" + 4 ;;
    ASSERT (V "o$b" <=? V "o" + 4 &&? V "o" + 4 + 1 <=? V "o$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   "$v" ::= V "v" ;;
   "$a" ::= V "o" + 8 ;;
   ASSERT (V "o$b" <=? V "o" + 8 &&? V "o" + 8 + 8 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  (G "ret_spare_k" ::= V "o" + 0 ;;
   G "ret_spare_k$b" ::= V "o$b" ;;
   G "ret_spare_k$e" ::= V "o$e") ;;
  RET

def emit_rBody : Cmd :=
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("o" ::= V "q" + 16 * V "n" ;;
   "o$b" ::= V "q$b" ;;
   "o$e" ::= V "q$e") ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.add 8 (V "n") 1 ;;
   "$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "o" + 0 ;;
   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 1 ;;
   "$a" ::= V "o" + 4 ;;
   ASSERT (V "o$b" <=? V "o" + 4 &&? V "o" + 4 + 1 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "o" + 8 ;;
  ASSERT (V "o$b" <=? V "o" + 8 &&? V "o" + 8 + 4 <=? V "o$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  SKIP

def emit_kBody : Cmd :=
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "n" >=? 48) STOP ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$a" ::= V "r" + 16 ;;
   "$v" ::= 768 ;;
   ASSERT (V "$v" >=? 0 &&? V "r$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "r$e") ;;
   "q" ::= V "$a" ;;
   "q$b" ::= V "$a" ;;
   "q$e" ::= V "$a" + V "$v") ;;
  ("o" ::= V "q" + 16 * V "n" ;;
   "o$b" ::= V "q$b" ;;
   "o$e" ::= V "q$e") ;;
  ("$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "n" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.add 8 (V "n") 1 ;;
   "$a" ::= V "r" + 4 ;;
   ASSERT (V "r$b" <=? V "r" + 4 &&? V "r" + 4 + 1 <=? V "r$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "o" + 0 ;;
   ASSERT (V "o$b" <=? V "o" + 0 &&? V "o" + 0 + 4 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= 2 ;;
   "$a" ::= V "o" + 4 ;;
   ASSERT (V "o$b" <=? V "o" + 4 &&? V "o" + 4 + 1 <=? V "o$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "$v" ::= V "v" ;;
  "$a" ::= V "o" + 8 ;;
  ASSERT (V "o$b" <=? V "o" + 8 &&? V "o" + 8 + 8 <=? V "o$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

/-- Operations on a machine-instruction record: pairs
of input bytes `(c, v)` pick, by `c % 8`, a register or immediate operand
appended, a register inserted at `v % (count + 1)` or an immediate appended
through the spare slot, the codes set and read, an operand inspected and
changed, the record emptied or reset, the count read. Operands are added
only while there are fewer than 46. The harness logs what it reads, then
the operands. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_nl" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar), ("h_n" : GVar), ("h_i" : GVar), ("h_k" : GVar), ("h_v" : GVar), ("h_empty" : GVar), ("h_h" : GVar), ("h_h$b" : GVar), ("h_h$e" : GVar), ("h_o" : GVar), ("h_o$b" : GVar), ("h_o$e" : GVar), ("h_x" : GVar), ("h_x$b" : GVar), ("h_x$e" : GVar), ("h_r" : GVar), ("h_r$b" : GVar), ("h_r$e" : GVar), ("h_off" : GVar), ("h_cnt" : GVar), ("h_go" : GVar), ("h_s" : GVar), ("h_sel" : GVar), ("h_det" : GVar), ("h_mode" : GVar), ("h_sz" : GVar), ("h_sz$b" : GVar), ("h_sz$e" : GVar), ("h_ss" : GVar), ("h_ss$b" : GVar), ("h_ss$e" : GVar), ("ret_rec_code" : GVar), ("ret_rec_pub" : GVar), ("ret_rec_nargs" : GVar), ("ret_arg_used" : GVar), ("ret_arg_is_r" : GVar), ("ret_arg_is_k" : GVar), ("ret_arg_r" : GVar), ("ret_arg_k" : GVar), ("ret_rec_arg" : GVar), ("ret_rec_arg$b" : GVar), ("ret_rec_arg$e" : GVar), ("ret_spare_r" : GVar), ("ret_spare_r$b" : GVar), ("ret_spare_r$e" : GVar), ("ret_spare_k" : GVar), ("ret_spare_k$b" : GVar), ("ret_spare_k$e" : GVar), ("ret_name_of" : GVar), ("ret_name_of$b" : GVar), ("ret_name_of$e" : GVar), ("f_room" : GVar), ("f_cnt" : GVar), ("f_dst" : GVar), ("f_dst$b" : GVar), ("f_dst$e" : GVar), ("ret_count16" : GVar), ("ret_count8" : GVar), ("ret_has8" : GVar), ("ret_has16" : GVar), ("ret_enc_find" : GVar), ("ret_in_word" : GVar), ("ret_in_half" : GVar), ("ret_map_find" : GVar), ("ret_pos_of" : GVar), ("ret_zs_cmp" : GVar), ("ret_id_of" : GVar), ("ret_arg_tied" : GVar), ("ret_arg_ties" : GVar), ("ret_op_kind" : GVar), ("ret_op_access" : GVar), ("ret_od_cond" : GVar), ("ret_od_opt" : GVar), ("ret_od_tied" : GVar), ("ret_od_rule" : GVar), ("ret_rec_has_cond" : GVar), ("ret_dl_val" : GVar), ("ret_dl_step" : GVar), ("ret_dl_live" : GVar), ("ret_cls_has" : GVar), ("ret_sub_of" : GVar), ("ret_super_of" : GVar), ("ret_str_dup" : GVar), ("ret_str_dup$b" : GVar), ("ret_str_dup$e" : GVar), ("ret_ids_table" : GVar), ("ret_ids_table$b" : GVar), ("ret_ids_table$e" : GVar), ("ret_cls_at" : GVar), ("ret_cls_at$b" : GVar), ("ret_cls_at$e" : GVar), ("h_p" : GVar), ("h_b" : GVar), ("h_a" : GVar), ("h_c" : GVar), ("h_t" : GVar), ("h_u" : GVar), ("h_w" : GVar), ("h_m" : GVar), ("h_d" : GVar), ("h_q1" : GVar), ("h_q1$b" : GVar), ("h_q1$e" : GVar), ("h_q2" : GVar), ("h_q2$b" : GVar), ("h_q2$e" : GVar), ("h_q3" : GVar), ("h_q3$b" : GVar), ("h_q3$e" : GVar), ("h_q4" : GVar), ("h_q4$b" : GVar), ("h_q4$e" : GVar), ("h_q5" : GVar), ("h_q5$b" : GVar), ("h_q5$e" : GVar)]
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
    (("rec_reset", proc ["r", "r$b", "r$e"] ["i", "q", "q$b", "q$e", "$a", "$v"] rec_resetBody) : PName × Proc),
    (("rec_empty", proc ["r", "r$b", "r$e"] ["$a", "$v"] rec_emptyBody) : PName × Proc),
    (("rec_put_at", proc ["r", "r$b", "r$e", "at", "a", "a$b", "a$e"] ["i", "n", "w0", "w1", "q", "q$b", "q$e", "d", "d$b", "d$e", "s", "s$b", "s$e", "$a", "$v"] rec_put_atBody) : PName × Proc),
    (("rec_set_code", proc ["r", "r$b", "r$e", "v"] ["$a", "$v"] rec_set_codeBody) : PName × Proc),
    (("rec_set_pub", proc ["r", "r$b", "r$e", "v"] ["$a", "$v"] rec_set_pubBody) : PName × Proc),
    (("rec_code", proc ["r", "r$b", "r$e"] ["v", "$a", "$v"] rec_codeBody) : PName × Proc),
    (("rec_pub", proc ["r", "r$b", "r$e"] ["v", "$a", "$v"] rec_pubBody) : PName × Proc),
    (("rec_arg", proc ["r", "r$b", "r$e", "i"] ["q", "q$b", "q$e", "$a", "$v"] rec_argBody) : PName × Proc),
    (("rec_nargs", proc ["r", "r$b", "r$e"] ["v", "$a", "$v"] rec_nargsBody) : PName × Proc),
    (("rec_append", proc ["r", "r$b", "r$e", "a", "a$b", "a$e"] ["n", "w0", "w1", "q", "q$b", "q$e", "d", "d$b", "d$e", "$a", "$v"] rec_appendBody) : PName × Proc),
    (("arg_used", proc ["a", "a$b", "a$e"] ["v", "$a", "$v"] arg_usedBody) : PName × Proc),
    (("arg_is_r", proc ["a", "a$b", "a$e"] ["v", "$a", "$v"] arg_is_rBody) : PName × Proc),
    (("arg_is_k", proc ["a", "a$b", "a$e"] ["v", "$a", "$v"] arg_is_kBody) : PName × Proc),
    (("arg_r", proc ["a", "a$b", "a$e"] ["v", "$a", "$v"] arg_rBody) : PName × Proc),
    (("arg_set_r", proc ["a", "a$b", "a$e", "v"] ["$a", "$v"] arg_set_rBody) : PName × Proc),
    (("arg_k", proc ["a", "a$b", "a$e"] ["v", "$a", "$v"] arg_kBody) : PName × Proc),
    (("arg_set_k", proc ["a", "a$b", "a$e", "v"] ["$a", "$v"] arg_set_kBody) : PName × Proc),
    (("spare_r", proc ["r", "r$b", "r$e", "v"] ["o", "o$b", "o$e", "$a", "$v"] spare_rBody) : PName × Proc),
    (("spare_k", proc ["r", "r$b", "r$e", "v"] ["o", "o$b", "o$e", "$a", "$v"] spare_kBody) : PName × Proc),
    (("emit_r", proc ["r", "r$b", "r$e", "v"] ["n", "q", "q$b", "q$e", "o", "o$b", "o$e", "$a", "$v"] emit_rBody) : PName × Proc),
    (("emit_k", proc ["r", "r$b", "r$e", "v"] ["n", "q", "q$b", "q$e", "o", "o$b", "o$e", "$a", "$v"] emit_kBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `65536` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 65536 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T1761
