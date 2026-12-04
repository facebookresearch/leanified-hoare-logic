/-
  memsafe benchmark `memsafe_156`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T156Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T156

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
  IF (G "$n" <? 1) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     G "h_cnt" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (BV.sub 64 (G "$n") 1 <? G "h_cnt" * 8) (
      G "h_short" ::= 1) (
      CALL "malloc" [G "h_cnt" * 8] ;;
      (G "h_ops" ::= G "ret_malloc" + 0 ;;
       G "h_ops$b" ::= G "ret_malloc$b" ;;
       G "h_ops$e" ::= G "ret_malloc$e") ;;
      CALL "memcpy" [G "h_ops" + 0, G "h_ops$b", G "h_ops$e", G "$in" + 1, G "$in$b", G "$in$e", G "h_cnt" * 8] ;;
      (G "h_pkt" ::= G "$in" + (1 + G "h_cnt" * 8) ;;
       G "h_pkt$b" ::= G "$in$b" ;;
       G "h_pkt$e" ::= G "$in$e") ;;
      G "h_pkt_n" ::= BV.cast 32 (BV.sub 64 (BV.sub 64 (G "$n") 1) (G "h_cnt" * 8)) ;;
      CALL "check_entry" [G "h_ops" + 0, G "h_ops$b", G "h_ops$e", G "h_cnt"] ;;
      G "h_r" ::= G "ret_check_entry"))

def check_entryBody : Cmd :=
  CALL "check_ops" [V "ops" + 0, V "ops$b", V "ops$e", V "n"] ;;
  G "ret_check_entry" ::= G "ret_check_ops" ;;
  RET

def check_opsBody : Cmd :=
  WHEN (V "n" <? 1) (
    G "ret_check_ops" ::= 0 ;;
    RET) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? BV.cast 32 (V "n")) (
    ("cur" ::= V "ops" + V "i" * 8 ;;
     "cur$b" ::= V "ops$b" ;;
     "cur$e" ::= V "ops$e") ;;
    ("$a" ::= V "cur" + 0 ;;
     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
     "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    IF (BV.band 16 (V "code") 7 ==? 0) (
      ("$a" ::= V "cur" + 0 ;;
       ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
       "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (BV.band 16 (V "code") 224 ==? 0) (
        SKIP) (
        IF (BV.band 16 (V "code") 224 ==? 32) (
          SKIP) (
          IF (BV.band 16 (V "code") 224 ==? 64) (
            SKIP) (
            IF (BV.band 16 (V "code") 224 ==? 160) (
              SKIP) (
              IF (BV.band 16 (V "code") 224 ==? 96) (
                ("$a" ::= V "cur" + 4 ;;
                 ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 4 <=? V "cur$e") ;;
                 "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                WHEN (V "a" >=? 16) (
                  G "ret_check_ops" ::= 0 ;;
                  RET)) (
                IF (BV.band 16 (V "code") 224 ==? 128) (
                  SKIP) (
                  G "ret_check_ops" ::= 0 ;;
                  RET))))))) (
      IF (BV.band 16 (V "code") 7 ==? 1) (
        ("$a" ::= V "cur" + 0 ;;
         ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
         "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        IF (BV.band 16 (V "code") 224 ==? 0) (
          SKIP) (
          IF (BV.band 16 (V "code") 224 ==? 32) (
            SKIP) (
            IF (BV.band 16 (V "code") 224 ==? 64) (
              SKIP) (
              IF (BV.band 16 (V "code") 224 ==? 160) (
                SKIP) (
                IF (BV.band 16 (V "code") 224 ==? 96) (
                  ("$a" ::= V "cur" + 4 ;;
                   ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 4 <=? V "cur$e") ;;
                   "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                  WHEN (V "a" >=? 16) (
                    G "ret_check_ops" ::= 0 ;;
                    RET)) (
                  IF (BV.band 16 (V "code") 224 ==? 128) (
                    SKIP) (
                    G "ret_check_ops" ::= 0 ;;
                    RET))))))) (
        IF (BV.band 16 (V "code") 7 ==? 2) (
          ("$a" ::= V "cur" + 4 ;;
           ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 4 <=? V "cur$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHEN (V "a" >=? 16) (
            G "ret_check_ops" ::= 0 ;;
            RET)) (
          IF (BV.band 16 (V "code") 7 ==? 3) (
            ("$a" ::= V "cur" + 4 ;;
             ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 4 <=? V "cur$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            WHEN (V "a" >=? 16) (
              G "ret_check_ops" ::= 0 ;;
              RET)) (
            IF (BV.band 16 (V "code") 7 ==? 4) (
              ("$a" ::= V "cur" + 0 ;;
               ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
               "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              IF (BV.band 16 (V "code") 240 ==? 0) (
                SKIP) (
                IF (BV.band 16 (V "code") 240 ==? 16) (
                  SKIP) (
                  IF (BV.band 16 (V "code") 240 ==? 32) (
                    SKIP) (
                    IF (BV.band 16 (V "code") 240 ==? 64) (
                      SKIP) (
                      IF (BV.band 16 (V "code") 240 ==? 80) (
                        SKIP) (
                        IF (BV.band 16 (V "code") 240 ==? 160) (
                          SKIP) (
                          IF (BV.band 16 (V "code") 240 ==? 96) (
                            SKIP) (
                            IF (BV.band 16 (V "code") 240 ==? 112) (
                              SKIP) (
                              IF (BV.band 16 (V "code") 240 ==? 128) (
                                SKIP) (
                                IF (BV.band 16 (V "code") 240 ==? 48) (
                                  ("$a" ::= V "cur" + 0 ;;
                                   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
                                   "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                                  WHEN (BV.band 16 (V "code") 8 ==? 0) (
                                    ("$a" ::= V "cur" + 4 ;;
                                     ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 4 <=? V "cur$e") ;;
                                     "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                    WHEN (V "a" ==? 0) (
                                      G "ret_check_ops" ::= 0 ;;
                                      RET))) (
                                  IF (BV.band 16 (V "code") 240 ==? 144) (
                                    ("$a" ::= V "cur" + 0 ;;
                                     ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
                                     "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                                    WHEN (BV.band 16 (V "code") 8 ==? 0) (
                                      ("$a" ::= V "cur" + 4 ;;
                                       ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 4 <=? V "cur$e") ;;
                                       "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                      WHEN (V "a" ==? 0) (
                                        G "ret_check_ops" ::= 0 ;;
                                        RET))) (
                                    G "ret_check_ops" ::= 0 ;;
                                    RET)))))))))))) (
              IF (BV.band 16 (V "code") 7 ==? 5) (
                "from" ::= BV.add 32 (V "i") 1 ;;
                ("$a" ::= V "cur" + 0 ;;
                 ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
                 "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                IF (BV.band 16 (V "code") 240 ==? 0) (
                  ("$a" ::= V "cur" + 4 ;;
                   ASSERT (V "cur$b" <=? V "cur" + 4 &&? V "cur" + 4 + 4 <=? V "cur$e") ;;
                   "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                  WHEN (BV.cast 32 (V "n") <=? BV.add 32 (V "from") (V "a")) (
                    G "ret_check_ops" ::= 0 ;;
                    RET)) (
                  IF (BV.band 16 (V "code") 240 ==? 16) (
                    ("$a" ::= V "cur" + 2 ;;
                     ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
                     "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                    IF (BV.cast 32 (V "n") <=? BV.add 32 (V "from") (V "t")) (
                      G "ret_check_ops" ::= 0 ;;
                      RET) (
                      ("$a" ::= V "cur" + 3 ;;
                       ASSERT (V "cur$b" <=? V "cur" + 3 &&? V "cur" + 3 + 1 <=? V "cur$e") ;;
                       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                      WHEN (BV.cast 32 (V "n") <=? BV.add 32 (V "from") (V "t")) (
                        G "ret_check_ops" ::= 0 ;;
                        RET))) (
                    IF (BV.band 16 (V "code") 240 ==? 32) (
                      ("$a" ::= V "cur" + 2 ;;
                       ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
                       "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                      IF (BV.cast 32 (V "n") <=? BV.add 32 (V "from") (V "t")) (
                        G "ret_check_ops" ::= 0 ;;
                        RET) (
                        ("$a" ::= V "cur" + 3 ;;
                         ASSERT (V "cur$b" <=? V "cur" + 3 &&? V "cur" + 3 + 1 <=? V "cur$e") ;;
                         "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (BV.cast 32 (V "n") <=? BV.add 32 (V "from") (V "t")) (
                          G "ret_check_ops" ::= 0 ;;
                          RET))) (
                      IF (BV.band 16 (V "code") 240 ==? 48) (
                        ("$a" ::= V "cur" + 2 ;;
                         ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
                         "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                        IF (BV.cast 32 (V "n") <=? BV.add 32 (V "from") (V "t")) (
                          G "ret_check_ops" ::= 0 ;;
                          RET) (
                          ("$a" ::= V "cur" + 3 ;;
                           ASSERT (V "cur$b" <=? V "cur" + 3 &&? V "cur" + 3 + 1 <=? V "cur$e") ;;
                           "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                          WHEN (BV.cast 32 (V "n") <=? BV.add 32 (V "from") (V "t")) (
                            G "ret_check_ops" ::= 0 ;;
                            RET))) (
                        IF (BV.band 16 (V "code") 240 ==? 64) (
                          ("$a" ::= V "cur" + 2 ;;
                           ASSERT (V "cur$b" <=? V "cur" + 2 &&? V "cur" + 2 + 1 <=? V "cur$e") ;;
                           "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                          IF (BV.cast 32 (V "n") <=? BV.add 32 (V "from") (V "t")) (
                            G "ret_check_ops" ::= 0 ;;
                            RET) (
                            ("$a" ::= V "cur" + 3 ;;
                             ASSERT (V "cur$b" <=? V "cur" + 3 &&? V "cur" + 3 + 1 <=? V "cur$e") ;;
                             "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                            WHEN (BV.cast 32 (V "n") <=? BV.add 32 (V "from") (V "t")) (
                              G "ret_check_ops" ::= 0 ;;
                              RET))) (
                          G "ret_check_ops" ::= 0 ;;
                          RET)))))) (
                IF (BV.band 16 (V "code") 7 ==? 6) (
                  SKIP) (
                  IF (BV.band 16 (V "code") 7 ==? 7) (
                    SKIP) (
                    G "ret_check_ops" ::= 0 ;;
                    RET)))))))) ;;
    "i" ::= BV.add 32 (V "i") 1) ;;
  ("cur" ::= V "ops" + (V "n" - 1) * 8 ;;
   "cur$b" ::= V "ops$b" ;;
   "cur$e" ::= V "ops$e") ;;
  ("$a" ::= V "cur" + 0 ;;
   ASSERT (V "cur$b" <=? V "cur" + 0 &&? V "cur" + 0 + 2 <=? V "cur$e") ;;
   "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
  IF (BV.band 16 (V "code") 7 ==? 6) (
    G "ret_check_ops" ::= 1 ;;
    RET) (
    G "ret_check_ops" ::= 0 ;;
    RET)

/-- The program checker of the library code alone, on a program from the
input (`loadOps`): the first byte is the instruction count, the next bytes
the instructions. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_check_ops" : GVar), ("ret_check_entry" : GVar), ("ret_exec_aux" : GVar), ("ret_exec_plain" : GVar), ("ret_exec_entry" : GVar), ("ret_known_ops" : GVar), ("h_short" : GVar), ("h_cnt" : GVar), ("h_pkt_n" : GVar), ("h_ok" : GVar), ("h_known" : GVar), ("h_r" : GVar), ("h_ops" : GVar), ("h_ops$b" : GVar), ("h_ops$e" : GVar), ("h_pkt" : GVar), ("h_pkt$b" : GVar), ("h_pkt$e" : GVar)]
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
    ("main", proc [] ["$a", "$v"] mainBody),
    ("check_entry", proc ["ops", "ops$b", "ops$e", "n"] ["$a", "$v"] check_entryBody),
    ("check_ops", proc ["ops", "ops$b", "ops$e", "n"] ["i", "from", "code", "a", "t", "cur", "cur$b", "cur$e", "$a", "$v"] check_opsBody)]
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

end LHL.Bench.Memsafe.T156
