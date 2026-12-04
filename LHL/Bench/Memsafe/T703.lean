/-
  memsafe benchmark `memsafe_703`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T703Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-2-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T703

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
  (CALL "galloc" [256] ;;
   (G "g_map" ::= G "ret_galloc" + 0 ;;
    G "g_map$b" ::= G "ret_galloc$b" ;;
    G "g_map$e" ::= G "ret_galloc$e") ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? 256) (
     IF (V "i" <? 48) (
       "$v" ::= 0 ;;
       "$a" ::= G "g_map" + V "i" ;;
       ASSERT (G "g_map$b" <=? G "g_map" + V "i" &&? G "g_map" + V "i" + 1 <=? G "g_map$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) (
       IF (V "i" <? 58) (
         "$v" ::= 2 ;;
         "$a" ::= G "g_map" + V "i" ;;
         ASSERT (G "g_map$b" <=? G "g_map" + V "i" &&? G "g_map" + V "i" + 1 <=? G "g_map$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) (
         IF (V "i" <? 64) (
           "$v" ::= 0 ;;
           "$a" ::= G "g_map" + V "i" ;;
           ASSERT (G "g_map$b" <=? G "g_map" + V "i" &&? G "g_map" + V "i" + 1 <=? G "g_map$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) (
           IF (V "i" <? 127) (
             "$v" ::= 1 ;;
             "$a" ::= G "g_map" + V "i" ;;
             ASSERT (G "g_map$b" <=? G "g_map" + V "i" &&? G "g_map" + V "i" + 1 <=? G "g_map$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) (
             IF (V "i" ==? 127) (
               "$v" ::= 0 ;;
               "$a" ::= G "g_map" + V "i" ;;
               ASSERT (G "g_map$b" <=? G "g_map" + V "i" &&? G "g_map" + V "i" + 1 <=? G "g_map$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) (
               IF (V "i" ==? 128) (
                 "$v" ::= 1 ;;
                 "$a" ::= G "g_map" + V "i" ;;
                 ASSERT (G "g_map$b" <=? G "g_map" + V "i" &&? G "g_map" + V "i" + 1 <=? G "g_map$e") ;;
                 "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                 SKIP) (
                 IF (V "i" <? 255) (
                   "$v" ::= 3 ;;
                   "$a" ::= G "g_map" + V "i" ;;
                   ASSERT (G "g_map$b" <=? G "g_map" + V "i" &&? G "g_map" + V "i" + 1 <=? G "g_map$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP) (
                   "$v" ::= 0 ;;
                   "$a" ::= G "g_map" + V "i" ;;
                   ASSERT (G "g_map$b" <=? G "g_map" + V "i" &&? G "g_map" + V "i" + 1 <=? G "g_map$e") ;;
                   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                   SKIP))))))) ;;
     "i" ::= V "i" + 1)) ;;
  IF (BV.mul 64 8 (G "$n") !=? 0) (CALL "malloc" [BV.mul 64 8 (G "$n")]) (CALL "malloc" [4]) ;;
  (G "h_log" ::= G "ret_malloc" + 0 ;;
   G "h_log$b" ::= G "ret_malloc$b" ;;
   G "h_log$e" ::= G "ret_malloc$e") ;;
  WHEN (G "h_log" ==? 0) (
    G "h_nomem" ::= 1 ;;
    RET) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "$n") (
    CALL "back_to_head" [G "$in" + 0, G "$in$b", G "$in$e", G "$in" + V "i", G "$in$b", G "$in$e"] ;;
    ("r" ::= G "ret_back_to_head" + 0 ;;
     "r$b" ::= G "ret_back_to_head$b" ;;
     "r$e" ::= G "ret_back_to_head$e") ;;
    ("$v" ::= V "r" - G "$in" ;;
     "$a" ::= G "h_log" + 8 * V "i" ;;
     ASSERT (G "h_log$b" <=? G "h_log" + 8 * V "i" &&? G "h_log" + 8 * V "i" + 4 <=? G "h_log$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$a" ::= V "r" + 0 ;;
     ASSERT (V "r$b" <=? V "r" + 0 &&? V "r" + 0 + 1 <=? V "r$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("$v" ::= V "b" ;;
     "$a" ::= G "h_log" + (8 * V "i" + 4) ;;
     ASSERT (G "h_log$b" <=? G "h_log" + (8 * V "i" + 4) &&? G "h_log" + (8 * V "i" + 4) + 4 <=? G "h_log$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "i" ::= V "i" + 1)

def back_to_headBody : Cmd :=
  "st" ::= 0 ;;
  ("p" ::= V "s" + 0 ;;
   "p$b" ::= V "s$b" ;;
   "p$e" ::= V "s$e") ;;
  WHILE (V "start" <=? V "p") (
    (("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$a" ::= G "g_map" + V "x" ;;
     ASSERT (G "g_map$b" <=? G "g_map" + V "x" &&? G "g_map" + V "x" + 1 <=? G "g_map$e") ;;
     "k" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "st" ==? 0) (
      IF (V "k" ==? 0) (
        (G "ret_back_to_head" ::= V "s" + -0 ;;
         G "ret_back_to_head$b" ::= V "s$b" ;;
         G "ret_back_to_head$e" ::= V "s$e") ;;
        RET) (
        IF (V "k" ==? 1) ("st" ::= 1) (IF (V "k" ==? 2) ("st" ::= 2) ("st" ::= 3)))) (
      IF (V "st" ==? 1) (
        IF (V "k" ==? 0) (
          (G "ret_back_to_head" ::= V "s" + -0 ;;
           G "ret_back_to_head$b" ::= V "s$b" ;;
           G "ret_back_to_head$e" ::= V "s$e") ;;
          RET) (
          IF (V "k" ==? 1) (
            (G "ret_back_to_head" ::= V "s" + -0 ;;
             G "ret_back_to_head$b" ::= V "s$b" ;;
             G "ret_back_to_head$e" ::= V "s$e") ;;
            RET) (
            IF (V "k" ==? 2) (
              (G "ret_back_to_head" ::= V "s" + -0 ;;
               G "ret_back_to_head$b" ::= V "s$b" ;;
               G "ret_back_to_head$e" ::= V "s$e") ;;
              RET) (
              "st" ::= 4)))) (
        IF (V "st" ==? 2) (
          IF (V "k" ==? 0) (
            (G "ret_back_to_head" ::= V "s" + -0 ;;
             G "ret_back_to_head$b" ::= V "s$b" ;;
             G "ret_back_to_head$e" ::= V "s$e") ;;
            RET) (
            IF (V "k" ==? 1) (
              (G "ret_back_to_head" ::= V "s" + -0 ;;
               G "ret_back_to_head$b" ::= V "s$b" ;;
               G "ret_back_to_head$e" ::= V "s$e") ;;
              RET) (
              IF (V "k" ==? 2) (
                (G "ret_back_to_head" ::= V "s" + -0 ;;
                 G "ret_back_to_head$b" ::= V "s$b" ;;
                 G "ret_back_to_head$e" ::= V "s$e") ;;
                RET) (
                "st" ::= 6)))) (
          IF (V "st" ==? 3) (
            IF (V "k" ==? 0) (
              (G "ret_back_to_head" ::= V "s" + -0 ;;
               G "ret_back_to_head$b" ::= V "s$b" ;;
               G "ret_back_to_head$e" ::= V "s$e") ;;
              RET) (
              IF (V "k" ==? 1) (
                (G "ret_back_to_head" ::= V "s" + -0 ;;
                 G "ret_back_to_head$b" ::= V "s$b" ;;
                 G "ret_back_to_head$e" ::= V "s$e") ;;
                RET) (
                IF (V "k" ==? 2) ("st" ::= 15) ("st" ::= 4)))) (
            IF (V "st" ==? 4) (
              IF (V "k" ==? 0) (
                (G "ret_back_to_head" ::= V "s" + -1 ;;
                 G "ret_back_to_head$b" ::= V "s$b" ;;
                 G "ret_back_to_head$e" ::= V "s$e") ;;
                RET) (
                IF (V "k" ==? 1) (
                  (G "ret_back_to_head" ::= V "s" + -1 ;;
                   G "ret_back_to_head$b" ::= V "s$b" ;;
                   G "ret_back_to_head$e" ::= V "s$e") ;;
                  RET) (
                  IF (V "k" ==? 2) (
                    (G "ret_back_to_head" ::= V "s" + -1 ;;
                     G "ret_back_to_head$b" ::= V "s$b" ;;
                     G "ret_back_to_head$e" ::= V "s$e") ;;
                    RET) (
                    "st" ::= 5)))) (
              IF (V "st" ==? 5) (
                IF (V "k" ==? 0) (
                  (G "ret_back_to_head" ::= V "s" + -0 ;;
                   G "ret_back_to_head$b" ::= V "s$b" ;;
                   G "ret_back_to_head$e" ::= V "s$e") ;;
                  RET) (
                  IF (V "k" ==? 1) (
                    (G "ret_back_to_head" ::= V "s" + -0 ;;
                     G "ret_back_to_head$b" ::= V "s$b" ;;
                     G "ret_back_to_head$e" ::= V "s$e") ;;
                    RET) (
                    IF (V "k" ==? 2) (
                      (G "ret_back_to_head" ::= V "s" + -0 ;;
                       G "ret_back_to_head$b" ::= V "s$b" ;;
                       G "ret_back_to_head$e" ::= V "s$e") ;;
                      RET) (
                      "st" ::= 4)))) (
                IF (V "st" ==? 6) (
                  IF (V "k" ==? 0) (
                    (G "ret_back_to_head" ::= V "s" + -1 ;;
                     G "ret_back_to_head$b" ::= V "s$b" ;;
                     G "ret_back_to_head$e" ::= V "s$e") ;;
                    RET) (
                    IF (V "k" ==? 1) (
                      (G "ret_back_to_head" ::= V "s" + -1 ;;
                       G "ret_back_to_head$b" ::= V "s$b" ;;
                       G "ret_back_to_head$e" ::= V "s$e") ;;
                      RET) (
                      IF (V "k" ==? 2) ("st" ::= 8) ("st" ::= 5)))) (
                  IF (V "st" ==? 7) (
                    IF (V "k" ==? 0) (
                      (G "ret_back_to_head" ::= V "s" + -1 ;;
                       G "ret_back_to_head$b" ::= V "s$b" ;;
                       G "ret_back_to_head$e" ::= V "s$e") ;;
                      RET) (
                      IF (V "k" ==? 1) (
                        (G "ret_back_to_head" ::= V "s" + -1 ;;
                         G "ret_back_to_head$b" ::= V "s$b" ;;
                         G "ret_back_to_head$e" ::= V "s$e") ;;
                        RET) (
                        IF (V "k" ==? 2) ("st" ::= 8) ("st" ::= 11)))) (
                    IF (V "st" ==? 8) (
                      IF (V "k" ==? 0) (
                        (G "ret_back_to_head" ::= V "s" + -1 ;;
                         G "ret_back_to_head$b" ::= V "s$b" ;;
                         G "ret_back_to_head$e" ::= V "s$e") ;;
                        RET) (
                        IF (V "k" ==? 1) (
                          (G "ret_back_to_head" ::= V "s" + -1 ;;
                           G "ret_back_to_head$b" ::= V "s$b" ;;
                           G "ret_back_to_head$e" ::= V "s$e") ;;
                          RET) (
                          IF (V "k" ==? 2) (
                            (G "ret_back_to_head" ::= V "s" + -1 ;;
                             G "ret_back_to_head$b" ::= V "s$b" ;;
                             G "ret_back_to_head$e" ::= V "s$e") ;;
                            RET) (
                            "st" ::= 9)))) (
                      IF (V "st" ==? 9) (
                        IF (V "k" ==? 0) (
                          (G "ret_back_to_head" ::= V "s" + -3 ;;
                           G "ret_back_to_head$b" ::= V "s$b" ;;
                           G "ret_back_to_head$e" ::= V "s$e") ;;
                          RET) (
                          IF (V "k" ==? 1) (
                            (G "ret_back_to_head" ::= V "s" + -3 ;;
                             G "ret_back_to_head$b" ::= V "s$b" ;;
                             G "ret_back_to_head$e" ::= V "s$e") ;;
                            RET) (
                            IF (V "k" ==? 2) ("st" ::= 10) ("st" ::= 13)))) (
                        IF (V "st" ==? 10) (
                          IF (V "k" ==? 0) (
                            (G "ret_back_to_head" ::= V "s" + -3 ;;
                             G "ret_back_to_head$b" ::= V "s$b" ;;
                             G "ret_back_to_head$e" ::= V "s$e") ;;
                            RET) (
                            IF (V "k" ==? 1) (
                              (G "ret_back_to_head" ::= V "s" + -3 ;;
                               G "ret_back_to_head$b" ::= V "s$b" ;;
                               G "ret_back_to_head$e" ::= V "s$e") ;;
                              RET) (
                              IF (V "k" ==? 2) (
                                (G "ret_back_to_head" ::= V "s" + -3 ;;
                                 G "ret_back_to_head$b" ::= V "s$b" ;;
                                 G "ret_back_to_head$e" ::= V "s$e") ;;
                                RET) (
                                "st" ::= 7)))) (
                          IF (V "st" ==? 11) (
                            IF (V "k" ==? 0) (
                              (G "ret_back_to_head" ::= V "s" + -3 ;;
                               G "ret_back_to_head$b" ::= V "s$b" ;;
                               G "ret_back_to_head$e" ::= V "s$e") ;;
                              RET) (
                              IF (V "k" ==? 1) (
                                (G "ret_back_to_head" ::= V "s" + -3 ;;
                                 G "ret_back_to_head$b" ::= V "s$b" ;;
                                 G "ret_back_to_head$e" ::= V "s$e") ;;
                                RET) (
                                IF (V "k" ==? 2) (
                                  (G "ret_back_to_head" ::= V "s" + -3 ;;
                                   G "ret_back_to_head$b" ::= V "s$b" ;;
                                   G "ret_back_to_head$e" ::= V "s$e") ;;
                                  RET) (
                                  "st" ::= 12)))) (
                            IF (V "st" ==? 12) (
                              IF (V "k" ==? 0) (
                                (G "ret_back_to_head" ::= V "s" + -1 ;;
                                 G "ret_back_to_head$b" ::= V "s$b" ;;
                                 G "ret_back_to_head$e" ::= V "s$e") ;;
                                RET) (
                                IF (V "k" ==? 1) (
                                  (G "ret_back_to_head" ::= V "s" + -1 ;;
                                   G "ret_back_to_head$b" ::= V "s$b" ;;
                                   G "ret_back_to_head$e" ::= V "s$e") ;;
                                  RET) (
                                  IF (V "k" ==? 2) (
                                    (G "ret_back_to_head" ::= V "s" + -1 ;;
                                     G "ret_back_to_head$b" ::= V "s$b" ;;
                                     G "ret_back_to_head$e" ::= V "s$e") ;;
                                    RET) (
                                    "st" ::= 11)))) (
                              IF (V "st" ==? 13) (
                                IF (V "k" ==? 0) (
                                  (G "ret_back_to_head" ::= V "s" + -1 ;;
                                   G "ret_back_to_head$b" ::= V "s$b" ;;
                                   G "ret_back_to_head$e" ::= V "s$e") ;;
                                  RET) (
                                  IF (V "k" ==? 1) (
                                    (G "ret_back_to_head" ::= V "s" + -1 ;;
                                     G "ret_back_to_head$b" ::= V "s$b" ;;
                                     G "ret_back_to_head$e" ::= V "s$e") ;;
                                    RET) (
                                    IF (V "k" ==? 2) (
                                      (G "ret_back_to_head" ::= V "s" + -1 ;;
                                       G "ret_back_to_head$b" ::= V "s$b" ;;
                                       G "ret_back_to_head$e" ::= V "s$e") ;;
                                      RET) (
                                      "st" ::= 14)))) (
                                IF (V "st" ==? 14) (
                                  IF (V "k" ==? 0) (
                                    (G "ret_back_to_head" ::= V "s" + -3 ;;
                                     G "ret_back_to_head$b" ::= V "s$b" ;;
                                     G "ret_back_to_head$e" ::= V "s$e") ;;
                                    RET) (
                                    IF (V "k" ==? 1) (
                                      (G "ret_back_to_head" ::= V "s" + -3 ;;
                                       G "ret_back_to_head$b" ::= V "s$b" ;;
                                       G "ret_back_to_head$e" ::= V "s$e") ;;
                                      RET) (
                                      IF (V "k" ==? 2) (
                                        (G "ret_back_to_head" ::= V "s" + -3 ;;
                                         G "ret_back_to_head$b" ::= V "s$b" ;;
                                         G "ret_back_to_head$e" ::= V "s$e") ;;
                                        RET) (
                                        "st" ::= 13)))) (
                                  IF (V "st" ==? 15) (
                                    IF (V "k" ==? 0) (
                                      (G "ret_back_to_head" ::= V "s" + -0 ;;
                                       G "ret_back_to_head$b" ::= V "s$b" ;;
                                       G "ret_back_to_head$e" ::= V "s$e") ;;
                                      RET) (
                                      IF (V "k" ==? 1) (
                                        (G "ret_back_to_head" ::= V "s" + -0 ;;
                                         G "ret_back_to_head$b" ::= V "s$b" ;;
                                         G "ret_back_to_head$e" ::= V "s$e") ;;
                                        RET) (
                                        IF (V "k" ==? 2) (
                                          (G "ret_back_to_head" ::= V "s" + -0 ;;
                                           G "ret_back_to_head$b" ::= V "s$b" ;;
                                           G "ret_back_to_head$e" ::= V "s$e") ;;
                                          RET) (
                                          "st" ::= 16)))) (
                                    IF (V "st" ==? 16) (
                                      IF (V "k" ==? 0) (
                                        (G "ret_back_to_head" ::= V "s" + -2 ;;
                                         G "ret_back_to_head$b" ::= V "s$b" ;;
                                         G "ret_back_to_head$e" ::= V "s$e") ;;
                                        RET) (
                                        IF (V "k" ==? 1) (
                                          (G "ret_back_to_head" ::= V "s" + -2 ;;
                                           G "ret_back_to_head$b" ::= V "s$b" ;;
                                           G "ret_back_to_head$e" ::= V "s$e") ;;
                                          RET) (
                                          IF (V "k" ==? 2) ("st" ::= 17) ("st" ::= 19)))) (
                                      IF (V "st" ==? 17) (
                                        IF (V "k" ==? 0) (
                                          (G "ret_back_to_head" ::= V "s" + -2 ;;
                                           G "ret_back_to_head$b" ::= V "s$b" ;;
                                           G "ret_back_to_head$e" ::= V "s$e") ;;
                                          RET) (
                                          IF (V "k" ==? 1) (
                                            (G "ret_back_to_head" ::= V "s" + -2 ;;
                                             G "ret_back_to_head$b" ::= V "s$b" ;;
                                             G "ret_back_to_head$e" ::= V "s$e") ;;
                                            RET) (
                                            IF (V "k" ==? 2) (
                                              (G "ret_back_to_head" ::= V "s" + -2 ;;
                                               G "ret_back_to_head$b" ::= V "s$b" ;;
                                               G "ret_back_to_head$e" ::= V "s$e") ;;
                                              RET) (
                                              "st" ::= 18)))) (
                                        IF (V "st" ==? 18) (
                                          IF (V "k" ==? 0) (
                                            (G "ret_back_to_head" ::= V "s" + -0 ;;
                                             G "ret_back_to_head$b" ::= V "s$b" ;;
                                             G "ret_back_to_head$e" ::= V "s$e") ;;
                                            RET) (
                                            IF (V "k" ==? 1) (
                                              (G "ret_back_to_head" ::= V "s" + -0 ;;
                                               G "ret_back_to_head$b" ::= V "s$b" ;;
                                               G "ret_back_to_head$e" ::= V "s$e") ;;
                                              RET) (
                                              IF (V "k" ==? 2) ("st" ::= 15) ("st" ::= 21)))) (
                                          IF (V "st" ==? 19) (
                                            IF (V "k" ==? 0) (
                                              (G "ret_back_to_head" ::= V "s" + -0 ;;
                                               G "ret_back_to_head$b" ::= V "s$b" ;;
                                               G "ret_back_to_head$e" ::= V "s$e") ;;
                                              RET) (
                                              IF (V "k" ==? 1) (
                                                (G "ret_back_to_head" ::= V "s" + -0 ;;
                                                 G "ret_back_to_head$b" ::= V "s$b" ;;
                                                 G "ret_back_to_head$e" ::= V "s$e") ;;
                                                RET) (
                                                IF (V "k" ==? 2) (
                                                  (G "ret_back_to_head" ::= V "s" + -0 ;;
                                                   G "ret_back_to_head$b" ::= V "s$b" ;;
                                                   G "ret_back_to_head$e" ::= V "s$e") ;;
                                                  RET) (
                                                  "st" ::= 20)))) (
                                            IF (V "st" ==? 20) (
                                              IF (V "k" ==? 0) (
                                                (G "ret_back_to_head" ::= V "s" + -2 ;;
                                                 G "ret_back_to_head$b" ::= V "s$b" ;;
                                                 G "ret_back_to_head$e" ::= V "s$e") ;;
                                                RET) (
                                                IF (V "k" ==? 1) (
                                                  (G "ret_back_to_head" ::= V "s" + -2 ;;
                                                   G "ret_back_to_head$b" ::= V "s$b" ;;
                                                   G "ret_back_to_head$e" ::= V "s$e") ;;
                                                  RET) (
                                                  IF (V "k" ==? 2) (
                                                    (G "ret_back_to_head" ::= V "s" + -2 ;;
                                                     G "ret_back_to_head$b" ::= V "s$b" ;;
                                                     G "ret_back_to_head$e" ::= V "s$e") ;;
                                                    RET) (
                                                    "st" ::= 19)))) (
                                              IF (V "st" ==? 21) (
                                                IF (V "k" ==? 0) (
                                                  (G "ret_back_to_head" ::= V "s" + -2 ;;
                                                   G "ret_back_to_head$b" ::= V "s$b" ;;
                                                   G "ret_back_to_head$e" ::= V "s$e") ;;
                                                  RET) (
                                                  IF (V "k" ==? 1) (
                                                    (G "ret_back_to_head" ::= V "s" + -2 ;;
                                                     G "ret_back_to_head$b" ::= V "s$b" ;;
                                                     G "ret_back_to_head$e" ::= V "s$e") ;;
                                                    RET) (
                                                    IF (V "k" ==? 2) (
                                                      (G "ret_back_to_head" ::= V "s" + -2 ;;
                                                       G "ret_back_to_head$b" ::= V "s$b" ;;
                                                       G "ret_back_to_head$e" ::= V "s$e") ;;
                                                      RET) (
                                                      "st" ::= 22)))) (
                                                IF (V "k" ==? 0) (
                                                  (G "ret_back_to_head" ::= V "s" + -0 ;;
                                                   G "ret_back_to_head$b" ::= V "s$b" ;;
                                                   G "ret_back_to_head$e" ::= V "s$e") ;;
                                                  RET) (
                                                  IF (V "k" ==? 1) (
                                                    (G "ret_back_to_head" ::= V "s" + -0 ;;
                                                     G "ret_back_to_head$b" ::= V "s$b" ;;
                                                     G "ret_back_to_head$e" ::= V "s$e") ;;
                                                    RET) (
                                                    IF (V "k" ==? 2) (
                                                      (G "ret_back_to_head" ::= V "s" + -0 ;;
                                                       G "ret_back_to_head$b" ::= V "s$b" ;;
                                                       G "ret_back_to_head$e" ::= V "s$e") ;;
                                                      RET) (
                                                      "st" ::= 21))))))))))))))))))))))))) ;;
    "p" ::= V "p" + -1 ;;
    "p$b" ::= V "p$b" ;;
    "p$e" ::= V "p$e") ;;
  IF (V "st" ==? 0) (
    (G "ret_back_to_head" ::= V "s" + -0 ;;
     G "ret_back_to_head$b" ::= V "s$b" ;;
     G "ret_back_to_head$e" ::= V "s$e") ;;
    RET) (
    IF (V "st" ==? 1) (
      (G "ret_back_to_head" ::= V "s" + -0 ;;
       G "ret_back_to_head$b" ::= V "s$b" ;;
       G "ret_back_to_head$e" ::= V "s$e") ;;
      RET) (
      IF (V "st" ==? 2) (
        (G "ret_back_to_head" ::= V "s" + -0 ;;
         G "ret_back_to_head$b" ::= V "s$b" ;;
         G "ret_back_to_head$e" ::= V "s$e") ;;
        RET) (
        IF (V "st" ==? 3) (
          (G "ret_back_to_head" ::= V "s" + -0 ;;
           G "ret_back_to_head$b" ::= V "s$b" ;;
           G "ret_back_to_head$e" ::= V "s$e") ;;
          RET) (
          IF (V "st" ==? 4) (
            (G "ret_back_to_head" ::= V "s" + -1 ;;
             G "ret_back_to_head$b" ::= V "s$b" ;;
             G "ret_back_to_head$e" ::= V "s$e") ;;
            RET) (
            IF (V "st" ==? 5) (
              (G "ret_back_to_head" ::= V "s" + -0 ;;
               G "ret_back_to_head$b" ::= V "s$b" ;;
               G "ret_back_to_head$e" ::= V "s$e") ;;
              RET) (
              IF (V "st" ==? 6) (
                (G "ret_back_to_head" ::= V "s" + -1 ;;
                 G "ret_back_to_head$b" ::= V "s$b" ;;
                 G "ret_back_to_head$e" ::= V "s$e") ;;
                RET) (
                IF (V "st" ==? 7) (
                  (G "ret_back_to_head" ::= V "s" + -1 ;;
                   G "ret_back_to_head$b" ::= V "s$b" ;;
                   G "ret_back_to_head$e" ::= V "s$e") ;;
                  RET) (
                  IF (V "st" ==? 8) (
                    (G "ret_back_to_head" ::= V "s" + -1 ;;
                     G "ret_back_to_head$b" ::= V "s$b" ;;
                     G "ret_back_to_head$e" ::= V "s$e") ;;
                    RET) (
                    IF (V "st" ==? 9) (
                      (G "ret_back_to_head" ::= V "s" + -3 ;;
                       G "ret_back_to_head$b" ::= V "s$b" ;;
                       G "ret_back_to_head$e" ::= V "s$e") ;;
                      RET) (
                      IF (V "st" ==? 10) (
                        (G "ret_back_to_head" ::= V "s" + -3 ;;
                         G "ret_back_to_head$b" ::= V "s$b" ;;
                         G "ret_back_to_head$e" ::= V "s$e") ;;
                        RET) (
                        IF (V "st" ==? 11) (
                          (G "ret_back_to_head" ::= V "s" + -3 ;;
                           G "ret_back_to_head$b" ::= V "s$b" ;;
                           G "ret_back_to_head$e" ::= V "s$e") ;;
                          RET) (
                          IF (V "st" ==? 12) (
                            (G "ret_back_to_head" ::= V "s" + -1 ;;
                             G "ret_back_to_head$b" ::= V "s$b" ;;
                             G "ret_back_to_head$e" ::= V "s$e") ;;
                            RET) (
                            IF (V "st" ==? 13) (
                              (G "ret_back_to_head" ::= V "s" + -1 ;;
                               G "ret_back_to_head$b" ::= V "s$b" ;;
                               G "ret_back_to_head$e" ::= V "s$e") ;;
                              RET) (
                              IF (V "st" ==? 14) (
                                (G "ret_back_to_head" ::= V "s" + -3 ;;
                                 G "ret_back_to_head$b" ::= V "s$b" ;;
                                 G "ret_back_to_head$e" ::= V "s$e") ;;
                                RET) (
                                IF (V "st" ==? 15) (
                                  (G "ret_back_to_head" ::= V "s" + -0 ;;
                                   G "ret_back_to_head$b" ::= V "s$b" ;;
                                   G "ret_back_to_head$e" ::= V "s$e") ;;
                                  RET) (
                                  IF (V "st" ==? 16) (
                                    (G "ret_back_to_head" ::= V "s" + -2 ;;
                                     G "ret_back_to_head$b" ::= V "s$b" ;;
                                     G "ret_back_to_head$e" ::= V "s$e") ;;
                                    RET) (
                                    IF (V "st" ==? 17) (
                                      (G "ret_back_to_head" ::= V "s" + -2 ;;
                                       G "ret_back_to_head$b" ::= V "s$b" ;;
                                       G "ret_back_to_head$e" ::= V "s$e") ;;
                                      RET) (
                                      IF (V "st" ==? 18) (
                                        (G "ret_back_to_head" ::= V "s" + -0 ;;
                                         G "ret_back_to_head$b" ::= V "s$b" ;;
                                         G "ret_back_to_head$e" ::= V "s$e") ;;
                                        RET) (
                                        IF (V "st" ==? 19) (
                                          (G "ret_back_to_head" ::= V "s" + -0 ;;
                                           G "ret_back_to_head$b" ::= V "s$b" ;;
                                           G "ret_back_to_head$e" ::= V "s$e") ;;
                                          RET) (
                                          IF (V "st" ==? 20) (
                                            (G "ret_back_to_head" ::= V "s" + -2 ;;
                                             G "ret_back_to_head$b" ::= V "s$b" ;;
                                             G "ret_back_to_head$e" ::= V "s$e") ;;
                                            RET) (
                                            IF (V "st" ==? 21) (
                                              (G "ret_back_to_head" ::= V "s" + -2 ;;
                                               G "ret_back_to_head$b" ::= V "s$b" ;;
                                               G "ret_back_to_head$e" ::= V "s$e") ;;
                                              RET) (
                                              (G "ret_back_to_head" ::= V "s" + -0 ;;
                                               G "ret_back_to_head$b" ::= V "s$b" ;;
                                               G "ret_back_to_head$e" ::= V "s$e") ;;
                                              RET)))))))))))))))))))))) ;;
  (G "ret_back_to_head" ::= V "s" + 0 ;;
   G "ret_back_to_head$b" ::= V "s$b" ;;
   G "ret_back_to_head$e" ::= V "s$e") ;;
  RET

/-- A search, backwards from a position `s` towards `start`, for the first byte
of the character that holds `s`, in a multi-byte encoding with one-, two-
and four-byte characters (the byte classes of the library code). It is a
state machine over the classes of the bytes read, from `s` down; each state
either stops with a result `s - k` or moves on. The harness runs it for every
position of the input and reads the byte at each result; the results and
those bytes go to an array of two 32-bit entries per input byte. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_nomem" : GVar), ("ret_back_to_head" : GVar), ("ret_back_to_head$b" : GVar), ("ret_back_to_head$e" : GVar), ("g_map" : GVar), ("g_map$b" : GVar), ("g_map$e" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar)]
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
    ("main", proc [] ["i", "b", "r", "r$b", "r$e", "$a", "$v"] mainBody),
    ("back_to_head", proc ["start", "start$b", "start$e", "s", "s$b", "s$e"] ["st", "x", "k", "p", "p$b", "p$e", "$a", "$v"] back_to_headBody)]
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

end LHL.Bench.Memsafe.T703
