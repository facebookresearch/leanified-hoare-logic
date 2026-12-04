/-
  memsafe benchmark `memsafe_167`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T167Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T167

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
      G "h_ok" ::= G "ret_check_entry" ;;
      WHEN (G "h_ok" !=? 0) (
        CALL "known_ops" [G "h_ops" + 0, G "h_ops$b", G "h_ops$e", G "h_cnt"] ;;
        G "h_known" ::= G "ret_known_ops" ;;
        WHEN (G "h_known" !=? 0) (
          CALL "exec_entry" [G "h_ops" + 0, G "h_ops$b", G "h_ops$e", G "h_pkt" + 0, G "h_pkt$b", G "h_pkt$e", G "h_pkt_n", G "h_pkt_n"] ;;
          G "h_r" ::= G "ret_exec_entry"))))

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

def known_opsBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? V "n") (
    ("$a" ::= V "ops" + V "i" * 8 ;;
     ASSERT (V "ops$b" <=? V "ops" + V "i" * 8 &&? V "ops" + V "i" * 8 + 2 <=? V "ops$e") ;;
     "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
    "hit" ::= 0 ;;
    IF (V "code" ==? 6) (
      "hit" ::= 1) (
      IF (V "code" ==? 22) (
        "hit" ::= 1) (
        IF (V "code" ==? 32) (
          "hit" ::= 1) (
          IF (V "code" ==? 40) (
            "hit" ::= 1) (
            IF (V "code" ==? 48) (
              "hit" ::= 1) (
              IF (V "code" ==? 128) (
                "hit" ::= 1) (
                IF (V "code" ==? 129) (
                  "hit" ::= 1) (
                  IF (V "code" ==? 64) (
                    "hit" ::= 1) (
                    IF (V "code" ==? 72) (
                      "hit" ::= 1) (
                      IF (V "code" ==? 80) (
                        "hit" ::= 1) (
                        IF (V "code" ==? 177) (
                          "hit" ::= 1) (
                          IF (V "code" ==? 0) (
                            "hit" ::= 1) (
                            IF (V "code" ==? 1) (
                              "hit" ::= 1) (
                              IF (V "code" ==? 96) (
                                "hit" ::= 1) (
                                IF (V "code" ==? 97) (
                                  "hit" ::= 1) (
                                  IF (V "code" ==? 2) (
                                    "hit" ::= 1) (
                                    IF (V "code" ==? 3) (
                                      "hit" ::= 1) (
                                      IF (V "code" ==? 5) (
                                        "hit" ::= 1) (
                                        IF (V "code" ==? 37) (
                                          "hit" ::= 1) (
                                          IF (V "code" ==? 53) (
                                            "hit" ::= 1) (
                                            IF (V "code" ==? 21) (
                                              "hit" ::= 1) (
                                              IF (V "code" ==? 69) (
                                                "hit" ::= 1) (
                                                IF (V "code" ==? 45) (
                                                  "hit" ::= 1) (
                                                  IF (V "code" ==? 61) (
                                                    "hit" ::= 1) (
                                                    IF (V "code" ==? 29) (
                                                      "hit" ::= 1) (
                                                      IF (V "code" ==? 77) (
                                                        "hit" ::= 1) (
                                                        IF (V "code" ==? 12) (
                                                          "hit" ::= 1) (
                                                          IF (V "code" ==? 28) (
                                                            "hit" ::= 1) (
                                                            IF (V "code" ==? 44) (
                                                              "hit" ::= 1) (
                                                              IF (V "code" ==? 60) (
                                                                "hit" ::= 1) (
                                                                IF (V "code" ==? 156) (
                                                                  "hit" ::= 1) (
                                                                  IF (V "code" ==? 92) (
                                                                    "hit" ::= 1) (
                                                                    IF (V "code" ==? 76) (
                                                                      "hit" ::= 1) (
                                                                      IF (V "code" ==? 172) (
                                                                        "hit" ::= 1) (
                                                                        IF (V "code" ==? 108) (
                                                                          "hit" ::= 1) (
                                                                          IF (V "code" ==? 124) (
                                                                            "hit" ::= 1) (
                                                                            IF (V "code" ==? 4) (
                                                                              "hit" ::= 1) (
                                                                              IF (V "code" ==? 20) (
                                                                                "hit" ::= 1) (
                                                                                IF (V "code" ==? 36) (
                                                                                  "hit" ::= 1) (
                                                                                  IF (V "code" ==? 52) (
                                                                                    "hit" ::= 1) (
                                                                                    IF (V "code" ==? 148) (
                                                                                      "hit" ::= 1) (
                                                                                      IF (V "code" ==? 84) (
                                                                                        "hit" ::= 1) (
                                                                                        IF (V "code" ==? 68) (
                                                                                          "hit" ::= 1) (
                                                                                          IF (V "code" ==? 164) (
                                                                                            "hit" ::= 1) (
                                                                                            IF (V "code" ==? 100) (
                                                                                              "hit" ::= 1) (
                                                                                              IF (V "code" ==? 116) (
                                                                                                "hit" ::= 1) (
                                                                                                IF (V "code" ==? 132) (
                                                                                                  "hit" ::= 1) (
                                                                                                  IF (V "code" ==? 7) (
                                                                                                    "hit" ::= 1) (
                                                                                                    WHEN (V "code" ==? 135) (
                                                                                                      "hit" ::= 1))))))))))))))))))))))))))))))))))))))))))))))))) ;;
    WHEN (V "hit" ==? 0) (
      G "ret_known_ops" ::= 0 ;;
      RET) ;;
    "i" ::= V "i" + 1) ;;
  G "ret_known_ops" ::= 1 ;;
  RET

def exec_entryBody : Cmd :=
  CALL "exec_plain" [V "pc" + 0, V "pc$b", V "pc$e", V "pkt" + 0, V "pkt$b", V "pkt$e", V "wire_n", V "pkt_n"] ;;
  G "ret_exec_entry" ::= G "ret_exec_plain" ;;
  RET

def exec_plainBody : Cmd :=
  CALL "exec_aux" [V "pc" + 0, V "pc$b", V "pc$e", V "pkt" + 0, V "pkt$b", V "pkt$e", V "wire_n", V "pkt_n", 0, 0, 0] ;;
  G "ret_exec_plain" ::= G "ret_exec_aux" ;;
  RET

def exec_auxBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [64] ;;
   ("scratch" ::= G "ret_alloca" + 0 ;;
    "scratch$b" ::= G "ret_alloca$b" ;;
    "scratch$e" ::= G "ret_alloca$e") ;;
   WHEN (V "pc" ==? 0) (
     G "ret_exec_aux" ::= 4294967295 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "acc" ::= 0 ;;
   "idx" ::= 0 ;;
   ("pc" ::= V "pc" + -8 ;;
    "pc$b" ::= V "pc$b" ;;
    "pc$e" ::= V "pc$e") ;;
   WHILE (1 ==? 1) (
     ("pc" ::= V "pc" + 8 ;;
      "pc$b" ::= V "pc$b" ;;
      "pc$e" ::= V "pc$e") ;;
     ("$a" ::= V "pc" + 0 ;;
      ASSERT (V "pc$b" <=? V "pc" + 0 &&? V "pc" + 0 + 2 <=? V "pc$e") ;;
      "code" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     IF (V "code" ==? 6) (
       ("$a" ::= V "pc" + 4 ;;
        ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
        "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       G "ret_exec_aux" ::= V "a" ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       IF (V "code" ==? 22) (
         G "ret_exec_aux" ::= V "acc" ;;
         G "stk_top" ::= V "$sp" ;;
         RET) (
         IF (V "code" ==? 32) (
           ("$a" ::= V "pc" + 4 ;;
            ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
            "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           "k" ::= V "a" ;;
           IF (V "pkt_n" <? V "k") (
             G "ret_exec_aux" ::= 0 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) (
             WHEN (BV.sub 32 (V "pkt_n") (V "k") <? 4) (
               G "ret_exec_aux" ::= 0 ;;
               G "stk_top" ::= V "$sp" ;;
               RET)) ;;
           ("$a" ::= V "pkt" + V "k" ;;
            ASSERT (V "pkt$b" <=? V "pkt" + V "k" &&? V "pkt" + V "k" + 4 <=? V "pkt$e") ;;
            "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           "acc" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "w") 255) 24) (BV.shl 32 (BV.band 32 (V "w") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "w") 16711680) 8) (BV.band 32 (BV.lshr 32 (V "w") 24) 255))) (
           IF (V "code" ==? 40) (
             ("$a" ::= V "pc" + 4 ;;
              ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
              "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
             "k" ::= V "a" ;;
             IF (V "pkt_n" <? V "k") (
               G "ret_exec_aux" ::= 0 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) (
               WHEN (BV.sub 32 (V "pkt_n") (V "k") <? 2) (
                 G "ret_exec_aux" ::= 0 ;;
                 G "stk_top" ::= V "$sp" ;;
                 RET)) ;;
             ("$a" ::= V "pkt" + V "k" ;;
              ASSERT (V "pkt$b" <=? V "pkt" + V "k" &&? V "pkt" + V "k" + 2 <=? V "pkt$e") ;;
              "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             "acc" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "w") 255) 8) (BV.lshr 16 (BV.band 16 (V "w") 65280) 8)) (
             IF (V "code" ==? 48) (
               ("$a" ::= V "pc" + 4 ;;
                ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
               IF (V "a" ==? 4294963244) (
                 WHEN (V "side" ==? 0) (
                   G "ret_exec_aux" ::= 0 ;;
                   G "stk_top" ::= V "$sp" ;;
                   RET) ;;
                 "$a" ::= V "side" + 2 ;;
                 ASSERT (V "side$b" <=? V "side" + 2 &&? V "side" + 2 + 2 <=? V "side$e") ;;
                 "acc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) (
                 IF (V "a" ==? 4294963248) (
                   WHEN (V "side" ==? 0) (
                     G "ret_exec_aux" ::= 0 ;;
                     G "stk_top" ::= V "$sp" ;;
                     RET) ;;
                   "$a" ::= V "side" + 0 ;;
                   ASSERT (V "side$b" <=? V "side" + 0 &&? V "side" + 0 + 2 <=? V "side$e") ;;
                   "acc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) (
                   ("$a" ::= V "pc" + 4 ;;
                    ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                   "k" ::= V "a" ;;
                   WHEN (V "pkt_n" <=? V "k") (
                     G "ret_exec_aux" ::= 0 ;;
                     G "stk_top" ::= V "$sp" ;;
                     RET) ;;
                   "$a" ::= V "pkt" + V "k" ;;
                   ASSERT (V "pkt$b" <=? V "pkt" + V "k" &&? V "pkt" + V "k" + 1 <=? V "pkt$e") ;;
                   "acc" ::= A "mem" (V "$a") + 256 * 0))) (
               IF (V "code" ==? 128) (
                 "acc" ::= V "wire_n") (
                 IF (V "code" ==? 129) (
                   "idx" ::= V "wire_n") (
                   IF (V "code" ==? 64) (
                     ("$a" ::= V "pc" + 4 ;;
                      ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                      "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     "k" ::= BV.add 32 (V "idx") (V "a") ;;
                     ("$a" ::= V "pc" + 4 ;;
                      ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                      "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     IF (V "pkt_n" <? V "a") (
                       G "ret_exec_aux" ::= 0 ;;
                       G "stk_top" ::= V "$sp" ;;
                       RET) (
                       ("$a" ::= V "pc" + 4 ;;
                        ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                        "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                       IF (BV.sub 32 (V "pkt_n") (V "a") <? V "idx") (
                         G "ret_exec_aux" ::= 0 ;;
                         G "stk_top" ::= V "$sp" ;;
                         RET) (
                         WHEN (BV.sub 32 (V "pkt_n") (V "k") <? 4) (
                           G "ret_exec_aux" ::= 0 ;;
                           G "stk_top" ::= V "$sp" ;;
                           RET))) ;;
                     ("$a" ::= V "pkt" + V "k" ;;
                      ASSERT (V "pkt$b" <=? V "pkt" + V "k" &&? V "pkt" + V "k" + 4 <=? V "pkt$e") ;;
                      "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                     "acc" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "w") 255) 24) (BV.shl 32 (BV.band 32 (V "w") 65280) 8)) (BV.bor 32 (BV.lshr 32 (BV.band 32 (V "w") 16711680) 8) (BV.band 32 (BV.lshr 32 (V "w") 24) 255))) (
                     IF (V "code" ==? 72) (
                       ("$a" ::= V "pc" + 4 ;;
                        ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                        "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                       "k" ::= BV.add 32 (V "idx") (V "a") ;;
                       IF (V "pkt_n" <? V "idx") (
                         G "ret_exec_aux" ::= 0 ;;
                         G "stk_top" ::= V "$sp" ;;
                         RET) (
                         ("$a" ::= V "pc" + 4 ;;
                          ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                          "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                         IF (BV.sub 32 (V "pkt_n") (V "idx") <? V "a") (
                           G "ret_exec_aux" ::= 0 ;;
                           G "stk_top" ::= V "$sp" ;;
                           RET) (
                           WHEN (BV.sub 32 (V "pkt_n") (V "k") <? 2) (
                             G "ret_exec_aux" ::= 0 ;;
                             G "stk_top" ::= V "$sp" ;;
                             RET))) ;;
                       ("$a" ::= V "pkt" + V "k" ;;
                        ASSERT (V "pkt$b" <=? V "pkt" + V "k" &&? V "pkt" + V "k" + 2 <=? V "pkt$e") ;;
                        "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                       "acc" ::= BV.bor 16 (BV.shl 16 (BV.band 16 (V "w") 255) 8) (BV.lshr 16 (BV.band 16 (V "w") 65280) 8)) (
                       IF (V "code" ==? 80) (
                         ("$a" ::= V "pc" + 4 ;;
                          ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                          "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                         "k" ::= BV.add 32 (V "idx") (V "a") ;;
                         ("$a" ::= V "pc" + 4 ;;
                          ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                          "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                         IF (V "pkt_n" <=? V "a") (
                           G "ret_exec_aux" ::= 0 ;;
                           G "stk_top" ::= V "$sp" ;;
                           RET) (
                           ("$a" ::= V "pc" + 4 ;;
                            ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                            "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                           WHEN (BV.sub 32 (V "pkt_n") (V "a") <=? V "idx") (
                             G "ret_exec_aux" ::= 0 ;;
                             G "stk_top" ::= V "$sp" ;;
                             RET)) ;;
                         "$a" ::= V "pkt" + V "k" ;;
                         ASSERT (V "pkt$b" <=? V "pkt" + V "k" &&? V "pkt" + V "k" + 1 <=? V "pkt$e") ;;
                         "acc" ::= A "mem" (V "$a") + 256 * 0) (
                         IF (V "code" ==? 177) (
                           ("$a" ::= V "pc" + 4 ;;
                            ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                            "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                           "k" ::= V "a" ;;
                           WHEN (V "pkt_n" <=? V "k") (
                             G "ret_exec_aux" ::= 0 ;;
                             G "stk_top" ::= V "$sp" ;;
                             RET) ;;
                           ("$a" ::= V "pc" + 4 ;;
                            ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                            "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                           ("$a" ::= V "pkt" + V "a" ;;
                            ASSERT (V "pkt$b" <=? V "pkt" + V "a" &&? V "pkt" + V "a" + 1 <=? V "pkt$e") ;;
                            "w" ::= A "mem" (V "$a") + 256 * 0) ;;
                           "idx" ::= BV.shl 32 (BV.band 32 (V "w") 15) 2) (
                           IF (V "code" ==? 0) (
                             ("$a" ::= V "pc" + 4 ;;
                              ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                              "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                             "acc" ::= V "a") (
                             IF (V "code" ==? 1) (
                               ("$a" ::= V "pc" + 4 ;;
                                ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                               "idx" ::= V "a") (
                               IF (V "code" ==? 96) (
                                 ("$a" ::= V "pc" + 4 ;;
                                  ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                  "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                 "$a" ::= V "scratch" + V "a" * 4 ;;
                                 ASSERT (V "scratch$b" <=? V "scratch" + V "a" * 4 &&? V "scratch" + V "a" * 4 + 4 <=? V "scratch$e") ;;
                                 "acc" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) (
                                 IF (V "code" ==? 97) (
                                   ("$a" ::= V "pc" + 4 ;;
                                    ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                   "$a" ::= V "scratch" + V "a" * 4 ;;
                                   ASSERT (V "scratch$b" <=? V "scratch" + V "a" * 4 &&? V "scratch" + V "a" * 4 + 4 <=? V "scratch$e") ;;
                                   "idx" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) (
                                   IF (V "code" ==? 2) (
                                     ("$a" ::= V "pc" + 4 ;;
                                      ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                      "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                     "$v" ::= V "acc" ;;
                                     "$a" ::= V "scratch" + V "a" * 4 ;;
                                     ASSERT (V "scratch$b" <=? V "scratch" + V "a" * 4 &&? V "scratch" + V "a" * 4 + 4 <=? V "scratch$e") ;;
                                     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                     SKIP) (
                                     IF (V "code" ==? 3) (
                                       ("$a" ::= V "pc" + 4 ;;
                                        ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                        "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                       "$v" ::= V "idx" ;;
                                       "$a" ::= V "scratch" + V "a" * 4 ;;
                                       ASSERT (V "scratch$b" <=? V "scratch" + V "a" * 4 &&? V "scratch" + V "a" * 4 + 4 <=? V "scratch$e") ;;
                                       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                                       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
                                       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
                                       SKIP) (
                                       IF (V "code" ==? 5) (
                                         ("$a" ::= V "pc" + 4 ;;
                                          ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                          "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                         WHEN (V "a" >=? 2147483648) (
                                           "a" ::= V "a" - 4294967296) ;;
                                         "pc" ::= V "pc" + V "a" * 8 ;;
                                         "pc$b" ::= V "pc$b" ;;
                                         "pc$e" ::= V "pc$e") (
                                         IF (V "code" ==? 37) (
                                           ("$a" ::= V "pc" + 4 ;;
                                            ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                            "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                           IF (V "a" <? V "acc") (
                                             ("$a" ::= V "pc" + 2 ;;
                                              ASSERT (V "pc$b" <=? V "pc" + 2 &&? V "pc" + 2 + 1 <=? V "pc$e") ;;
                                              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                             "pc" ::= V "pc" + V "t" * 8 ;;
                                             "pc$b" ::= V "pc$b" ;;
                                             "pc$e" ::= V "pc$e") (
                                             ("$a" ::= V "pc" + 3 ;;
                                              ASSERT (V "pc$b" <=? V "pc" + 3 &&? V "pc" + 3 + 1 <=? V "pc$e") ;;
                                              "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                             "pc" ::= V "pc" + V "t" * 8 ;;
                                             "pc$b" ::= V "pc$b" ;;
                                             "pc$e" ::= V "pc$e")) (
                                           IF (V "code" ==? 53) (
                                             ("$a" ::= V "pc" + 4 ;;
                                              ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                              "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                             IF (V "a" <=? V "acc") (
                                               ("$a" ::= V "pc" + 2 ;;
                                                ASSERT (V "pc$b" <=? V "pc" + 2 &&? V "pc" + 2 + 1 <=? V "pc$e") ;;
                                                "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                               "pc" ::= V "pc" + V "t" * 8 ;;
                                               "pc$b" ::= V "pc$b" ;;
                                               "pc$e" ::= V "pc$e") (
                                               ("$a" ::= V "pc" + 3 ;;
                                                ASSERT (V "pc$b" <=? V "pc" + 3 &&? V "pc" + 3 + 1 <=? V "pc$e") ;;
                                                "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                               "pc" ::= V "pc" + V "t" * 8 ;;
                                               "pc$b" ::= V "pc$b" ;;
                                               "pc$e" ::= V "pc$e")) (
                                             IF (V "code" ==? 21) (
                                               ("$a" ::= V "pc" + 4 ;;
                                                ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                               IF (V "acc" ==? V "a") (
                                                 ("$a" ::= V "pc" + 2 ;;
                                                  ASSERT (V "pc$b" <=? V "pc" + 2 &&? V "pc" + 2 + 1 <=? V "pc$e") ;;
                                                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                 "pc" ::= V "pc" + V "t" * 8 ;;
                                                 "pc$b" ::= V "pc$b" ;;
                                                 "pc$e" ::= V "pc$e") (
                                                 ("$a" ::= V "pc" + 3 ;;
                                                  ASSERT (V "pc$b" <=? V "pc" + 3 &&? V "pc" + 3 + 1 <=? V "pc$e") ;;
                                                  "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                 "pc" ::= V "pc" + V "t" * 8 ;;
                                                 "pc$b" ::= V "pc$b" ;;
                                                 "pc$e" ::= V "pc$e")) (
                                               IF (V "code" ==? 69) (
                                                 ("$a" ::= V "pc" + 4 ;;
                                                  ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                  "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                 IF (BV.band 32 (V "acc") (V "a") !=? 0) (
                                                   ("$a" ::= V "pc" + 2 ;;
                                                    ASSERT (V "pc$b" <=? V "pc" + 2 &&? V "pc" + 2 + 1 <=? V "pc$e") ;;
                                                    "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                   "pc" ::= V "pc" + V "t" * 8 ;;
                                                   "pc$b" ::= V "pc$b" ;;
                                                   "pc$e" ::= V "pc$e") (
                                                   ("$a" ::= V "pc" + 3 ;;
                                                    ASSERT (V "pc$b" <=? V "pc" + 3 &&? V "pc" + 3 + 1 <=? V "pc$e") ;;
                                                    "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                   "pc" ::= V "pc" + V "t" * 8 ;;
                                                   "pc$b" ::= V "pc$b" ;;
                                                   "pc$e" ::= V "pc$e")) (
                                                 IF (V "code" ==? 45) (
                                                   IF (V "idx" <? V "acc") (
                                                     ("$a" ::= V "pc" + 2 ;;
                                                      ASSERT (V "pc$b" <=? V "pc" + 2 &&? V "pc" + 2 + 1 <=? V "pc$e") ;;
                                                      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                     "pc" ::= V "pc" + V "t" * 8 ;;
                                                     "pc$b" ::= V "pc$b" ;;
                                                     "pc$e" ::= V "pc$e") (
                                                     ("$a" ::= V "pc" + 3 ;;
                                                      ASSERT (V "pc$b" <=? V "pc" + 3 &&? V "pc" + 3 + 1 <=? V "pc$e") ;;
                                                      "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                     "pc" ::= V "pc" + V "t" * 8 ;;
                                                     "pc$b" ::= V "pc$b" ;;
                                                     "pc$e" ::= V "pc$e")) (
                                                   IF (V "code" ==? 61) (
                                                     IF (V "idx" <=? V "acc") (
                                                       ("$a" ::= V "pc" + 2 ;;
                                                        ASSERT (V "pc$b" <=? V "pc" + 2 &&? V "pc" + 2 + 1 <=? V "pc$e") ;;
                                                        "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                       "pc" ::= V "pc" + V "t" * 8 ;;
                                                       "pc$b" ::= V "pc$b" ;;
                                                       "pc$e" ::= V "pc$e") (
                                                       ("$a" ::= V "pc" + 3 ;;
                                                        ASSERT (V "pc$b" <=? V "pc" + 3 &&? V "pc" + 3 + 1 <=? V "pc$e") ;;
                                                        "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                       "pc" ::= V "pc" + V "t" * 8 ;;
                                                       "pc$b" ::= V "pc$b" ;;
                                                       "pc$e" ::= V "pc$e")) (
                                                     IF (V "code" ==? 29) (
                                                       IF (V "acc" ==? V "idx") (
                                                         ("$a" ::= V "pc" + 2 ;;
                                                          ASSERT (V "pc$b" <=? V "pc" + 2 &&? V "pc" + 2 + 1 <=? V "pc$e") ;;
                                                          "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                         "pc" ::= V "pc" + V "t" * 8 ;;
                                                         "pc$b" ::= V "pc$b" ;;
                                                         "pc$e" ::= V "pc$e") (
                                                         ("$a" ::= V "pc" + 3 ;;
                                                          ASSERT (V "pc$b" <=? V "pc" + 3 &&? V "pc" + 3 + 1 <=? V "pc$e") ;;
                                                          "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                         "pc" ::= V "pc" + V "t" * 8 ;;
                                                         "pc$b" ::= V "pc$b" ;;
                                                         "pc$e" ::= V "pc$e")) (
                                                       IF (V "code" ==? 77) (
                                                         IF (BV.band 32 (V "acc") (V "idx") !=? 0) (
                                                           ("$a" ::= V "pc" + 2 ;;
                                                            ASSERT (V "pc$b" <=? V "pc" + 2 &&? V "pc" + 2 + 1 <=? V "pc$e") ;;
                                                            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                           "pc" ::= V "pc" + V "t" * 8 ;;
                                                           "pc$b" ::= V "pc$b" ;;
                                                           "pc$e" ::= V "pc$e") (
                                                           ("$a" ::= V "pc" + 3 ;;
                                                            ASSERT (V "pc$b" <=? V "pc" + 3 &&? V "pc" + 3 + 1 <=? V "pc$e") ;;
                                                            "t" ::= A "mem" (V "$a") + 256 * 0) ;;
                                                           "pc" ::= V "pc" + V "t" * 8 ;;
                                                           "pc$b" ::= V "pc$b" ;;
                                                           "pc$e" ::= V "pc$e")) (
                                                         IF (V "code" ==? 12) (
                                                           "acc" ::= BV.add 32 (V "acc") (V "idx")) (
                                                           IF (V "code" ==? 28) (
                                                             "acc" ::= BV.sub 32 (V "acc") (V "idx")) (
                                                             IF (V "code" ==? 44) (
                                                               "acc" ::= BV.mul 32 (V "acc") (V "idx")) (
                                                               IF (V "code" ==? 60) (
                                                                 WHEN (V "idx" ==? 0) (
                                                                   G "ret_exec_aux" ::= 0 ;;
                                                                   G "stk_top" ::= V "$sp" ;;
                                                                   RET) ;;
                                                                 "acc" ::= BV.udiv 32 (V "acc") (V "idx")) (
                                                                 IF (V "code" ==? 156) (
                                                                   WHEN (V "idx" ==? 0) (
                                                                     G "ret_exec_aux" ::= 0 ;;
                                                                     G "stk_top" ::= V "$sp" ;;
                                                                     RET) ;;
                                                                   "acc" ::= BV.urem 32 (V "acc") (V "idx")) (
                                                                   IF (V "code" ==? 92) (
                                                                     "acc" ::= BV.band 32 (V "acc") (V "idx")) (
                                                                     IF (V "code" ==? 76) (
                                                                       "acc" ::= BV.bor 32 (V "acc") (V "idx")) (
                                                                       IF (V "code" ==? 172) (
                                                                         "acc" ::= BV.xor 32 (V "acc") (V "idx")) (
                                                                         IF (V "code" ==? 108) (
                                                                           IF (V "idx" <? 32) (
                                                                             "acc" ::= BV.shl 32 (V "acc") (V "idx")) (
                                                                             "acc" ::= 0)) (
                                                                           IF (V "code" ==? 124) (
                                                                             IF (V "idx" <? 32) (
                                                                               "acc" ::= BV.lshr 32 (V "acc") (V "idx")) (
                                                                               "acc" ::= 0)) (
                                                                             IF (V "code" ==? 4) (
                                                                               ("$a" ::= V "pc" + 4 ;;
                                                                                ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                               "acc" ::= BV.add 32 (V "acc") (V "a")) (
                                                                               IF (V "code" ==? 20) (
                                                                                 ("$a" ::= V "pc" + 4 ;;
                                                                                  ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                  "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                                 "acc" ::= BV.sub 32 (V "acc") (V "a")) (
                                                                                 IF (V "code" ==? 36) (
                                                                                   ("$a" ::= V "pc" + 4 ;;
                                                                                    ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                                   "acc" ::= BV.mul 32 (V "acc") (V "a")) (
                                                                                   IF (V "code" ==? 52) (
                                                                                     ("$a" ::= V "pc" + 4 ;;
                                                                                      ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                      "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                                     "acc" ::= BV.udiv 32 (V "acc") (V "a")) (
                                                                                     IF (V "code" ==? 148) (
                                                                                       ("$a" ::= V "pc" + 4 ;;
                                                                                        ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                        "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                                       "acc" ::= BV.urem 32 (V "acc") (V "a")) (
                                                                                       IF (V "code" ==? 84) (
                                                                                         ("$a" ::= V "pc" + 4 ;;
                                                                                          ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                          "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                                         "acc" ::= BV.band 32 (V "acc") (V "a")) (
                                                                                         IF (V "code" ==? 68) (
                                                                                           ("$a" ::= V "pc" + 4 ;;
                                                                                            ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                            "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                                           "acc" ::= BV.bor 32 (V "acc") (V "a")) (
                                                                                           IF (V "code" ==? 164) (
                                                                                             ("$a" ::= V "pc" + 4 ;;
                                                                                              ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                              "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                                             "acc" ::= BV.xor 32 (V "acc") (V "a")) (
                                                                                             IF (V "code" ==? 100) (
                                                                                               ("$a" ::= V "pc" + 4 ;;
                                                                                                ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                                "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                                               "acc" ::= BV.shl 32 (V "acc") (BV.band 32 (V "a") 31)) (
                                                                                               IF (V "code" ==? 116) (
                                                                                                 ("$a" ::= V "pc" + 4 ;;
                                                                                                  ASSERT (V "pc$b" <=? V "pc" + 4 &&? V "pc" + 4 + 4 <=? V "pc$e") ;;
                                                                                                  "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
                                                                                                 "acc" ::= BV.lshr 32 (V "acc") (BV.band 32 (V "a") 31)) (
                                                                                                 IF (V "code" ==? 132) (
                                                                                                   "acc" ::= BV.sub 32 0 (V "acc")) (
                                                                                                   IF (V "code" ==? 7) (
                                                                                                     "idx" ::= V "acc") (
                                                                                                     IF (V "code" ==? 135) (
                                                                                                       "acc" ::= V "idx") (
                                                                                                       STOP))))))))))))))))))))))))))))))))))))))))))))))))))) ;;
  G "stk_top" ::= V "$sp"

/-- The checker and the interpreter of the library code on a program and a
buffer from the input (`loadOps`): a program the checker accepts, and whose
opcodes the interpreter all knows (`known_ops`), is run over the rest of the
input. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_check_ops" : GVar), ("ret_check_entry" : GVar), ("ret_exec_aux" : GVar), ("ret_exec_plain" : GVar), ("ret_exec_entry" : GVar), ("ret_known_ops" : GVar), ("h_short" : GVar), ("h_cnt" : GVar), ("h_pkt_n" : GVar), ("h_ok" : GVar), ("h_known" : GVar), ("h_r" : GVar), ("h_ops" : GVar), ("h_ops$b" : GVar), ("h_ops$e" : GVar), ("h_pkt" : GVar), ("h_pkt$b" : GVar), ("h_pkt$e" : GVar)]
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
    (("check_entry", proc ["ops", "ops$b", "ops$e", "n"] ["$a", "$v"] check_entryBody) : PName × Proc),
    (("check_ops", proc ["ops", "ops$b", "ops$e", "n"] ["i", "from", "code", "a", "t", "cur", "cur$b", "cur$e", "$a", "$v"] check_opsBody) : PName × Proc),
    (("known_ops", proc ["ops", "ops$b", "ops$e", "n"] ["i", "code", "hit", "$a", "$v"] known_opsBody) : PName × Proc),
    (("exec_entry", proc ["pc", "pc$b", "pc$e", "pkt", "pkt$b", "pkt$e", "wire_n", "pkt_n"] ["$a", "$v"] exec_entryBody) : PName × Proc),
    (("exec_plain", proc ["pc", "pc$b", "pc$e", "pkt", "pkt$b", "pkt$e", "wire_n", "pkt_n"] ["$a", "$v"] exec_plainBody) : PName × Proc),
    (("exec_aux", proc ["pc", "pc$b", "pc$e", "pkt", "pkt$b", "pkt$e", "wire_n", "pkt_n", "side", "side$b", "side$e"] ["acc", "idx", "k", "a", "t", "w", "code", "scratch", "scratch$b", "scratch$e", "$a", "$v", "$sp"] exec_auxBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T167
