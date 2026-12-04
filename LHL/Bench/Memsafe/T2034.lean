/-
  memsafe benchmark `memsafe_2034`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T2034Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T2034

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
  IF (G "$n" <? 3) (
    G "h_short" ::= 1) (
    ("$a" ::= G "$in" + 0 ;;
     ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_fmt" ::= V "x" % 15 ;;
    ("$a" ::= G "$in" + 1 ;;
     ASSERT (G "$in$b" <=? G "$in" + 1 &&? G "$in" + 1 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_w" ::= 1 + V "x" % 32 ;;
    ("$a" ::= G "$in" + 2 ;;
     ASSERT (G "$in$b" <=? G "$in" + 2 &&? G "$in" + 2 + 1 <=? G "$in$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_p" ::= V "x" ;;
    IF (G "h_fmt" ==? 0) (
      G "h_ct" ::= 0 ;;
      G "h_bd" ::= 1) (
      IF (G "h_fmt" ==? 1) (
        G "h_ct" ::= 0 ;;
        G "h_bd" ::= 2) (
        IF (G "h_fmt" ==? 2) (
          G "h_ct" ::= 0 ;;
          G "h_bd" ::= 4) (
          IF (G "h_fmt" ==? 3) (
            G "h_ct" ::= 0 ;;
            G "h_bd" ::= 8) (
            IF (G "h_fmt" ==? 4) (
              G "h_ct" ::= 0 ;;
              G "h_bd" ::= 16) (
              IF (G "h_fmt" ==? 5) (
                G "h_ct" ::= 2 ;;
                G "h_bd" ::= 8) (
                IF (G "h_fmt" ==? 6) (
                  G "h_ct" ::= 2 ;;
                  G "h_bd" ::= 16) (
                  IF (G "h_fmt" ==? 7) (
                    G "h_ct" ::= 3 ;;
                    G "h_bd" ::= 1) (
                    IF (G "h_fmt" ==? 8) (
                      G "h_ct" ::= 3 ;;
                      G "h_bd" ::= 2) (
                      IF (G "h_fmt" ==? 9) (
                        G "h_ct" ::= 3 ;;
                        G "h_bd" ::= 4) (
                        IF (G "h_fmt" ==? 10) (
                          G "h_ct" ::= 3 ;;
                          G "h_bd" ::= 8) (
                          IF (G "h_fmt" ==? 11) (
                            G "h_ct" ::= 4 ;;
                            G "h_bd" ::= 8) (
                            IF (G "h_fmt" ==? 12) (
                              G "h_ct" ::= 4 ;;
                              G "h_bd" ::= 16) (
                              IF (G "h_fmt" ==? 13) (
                                G "h_ct" ::= 6 ;;
                                G "h_bd" ::= 8) (
                                WHEN (G "h_fmt" ==? 14) (
                                  G "h_ct" ::= 6 ;;
                                  G "h_bd" ::= 16))))))))))))))) ;;
    CALL "mk_desc" [G "h_ct", G "h_bd", G "h_w"] ;;
    (G "h_ri" ::= G "ret_mk_desc" + 0 ;;
     G "h_ri$b" ::= G "ret_mk_desc$b" ;;
     G "h_ri$e" ::= G "ret_mk_desc$e") ;;
    IF (G "h_ri" ==? 0) (
      G "h_nomem" ::= 1) (
      IF (G "h_ct" ==? 2) (
        G "h_ch" ::= 3) (
        IF (G "h_ct" ==? 4) (
          G "h_ch" ::= 2) (
          IF (G "h_ct" ==? 6) (G "h_ch" ::= 4) (G "h_ch" ::= 1))) ;;
      IF (G "h_bd" * G "h_ch" >=? 8) (
        G "h_rb" ::= G "h_w" * (G "h_bd" * G "h_ch" / 8)) (
        G "h_rb" ::= (G "h_w" * (G "h_bd" * G "h_ch") + 7) / 8) ;;
      IF (G "h_p" % 2 ==? 1 &&? G "h_p" / 2 >? 0) (
        G "h_sz" ::= G "h_rb" ;;
        WHEN (G "h_sz" <? G "h_w" * 4) (G "h_sz" ::= G "h_w" * 4)) (
        G "h_sz" ::= G "h_rb" ;;
        WHEN (G "h_sz" <? G "h_w" * 3) (G "h_sz" ::= G "h_w" * 3)) ;;
      CALL "mk_line" [G "h_sz", G "$in" + 3, G "$in$b", G "$in$e", G "$n" - 3, G "h_rb"] ;;
      (G "h_row" ::= G "ret_mk_line" + 0 ;;
       G "h_row$b" ::= G "ret_mk_line$b" ;;
       G "h_row$e" ::= G "ret_mk_line$e") ;;
      IF (G "h_row" ==? 0) (
        G "h_nomem" ::= 1) (
        CALL "mk_ctx" [] ;;
        (G "h_c" ::= G "ret_mk_ctx" + 0 ;;
         G "h_c$b" ::= G "ret_mk_ctx$b" ;;
         G "h_c$e" ::= G "ret_mk_ctx$e") ;;
        CALL "malloc" [768] ;;
        (G "h_ta" ::= G "ret_malloc" + 0 ;;
         G "h_ta$b" ::= G "ret_malloc$b" ;;
         G "h_ta$e" ::= G "ret_malloc$e") ;;
        CALL "malloc" [256] ;;
        (G "h_tb" ::= G "ret_malloc" + 0 ;;
         G "h_tb$b" ::= G "ret_malloc$b" ;;
         G "h_tb$e" ::= G "ret_malloc$e") ;;
        IF (G "h_c" ==? 0 ||? G "h_ta" ==? 0 ||? G "h_tb" ==? 0) (
          G "h_nomem" ::= 1) (
          G "h_t" ::= 0 ;;
          WHILE (G "h_t" <? 256) (
            ("$v" ::= BV.cast 8 (G "h_t" * 3 + G "h_p") ;;
             "$a" ::= G "h_ta" + 3 * G "h_t" ;;
             ASSERT (G "h_ta$b" <=? G "h_ta" + 3 * G "h_t" &&? G "h_ta" + 3 * G "h_t" + 1 <=? G "h_ta$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= BV.cast 8 (G "h_t" * 4 + G "h_p") ;;
             "$a" ::= G "h_ta" + (3 * G "h_t" + 1) ;;
             ASSERT (G "h_ta$b" <=? G "h_ta" + (3 * G "h_t" + 1) &&? G "h_ta" + (3 * G "h_t" + 1) + 1 <=? G "h_ta$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= BV.cast 8 (G "h_t" * 5 + G "h_p") ;;
             "$a" ::= G "h_ta" + (3 * G "h_t" + 2) ;;
             ASSERT (G "h_ta$b" <=? G "h_ta" + (3 * G "h_t" + 2) &&? G "h_ta" + (3 * G "h_t" + 2) + 1 <=? G "h_ta$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            ("$v" ::= BV.cast 8 (7 * G "h_t" + G "h_p") ;;
             "$a" ::= G "h_tb" + G "h_t" ;;
             ASSERT (G "h_tb$b" <=? G "h_tb" + G "h_t" &&? G "h_tb" + G "h_t" + 1 <=? G "h_tb$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            G "h_t" ::= G "h_t" + 1) ;;
          IF (G "h_p" % 2 ==? 1) (G "h_u" ::= G "h_p" / 2) (G "h_u" ::= 0) ;;
          CALL "index_to_color" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_ri" + 0, G "h_ri$b", G "h_ri$e", G "h_row" + 0, G "h_row$b", G "h_row$e", G "h_ta" + 0, G "h_ta$b", G "h_ta$e", G "h_tb" + 0, G "h_tb$b", G "h_tb$e", G "h_u"]))))

def index_to_colorBody : Cmd :=
  ("$a" ::= V "ri" + 0 ;;
   ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
   "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$a" ::= V "ri" + 16 ;;
   ASSERT (V "ri$b" <=? V "ri" + 16 &&? V "ri" + 16 + 1 <=? V "ri$e") ;;
   "ct" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "ct" ==? 3) (
    ("$a" ::= V "ri" + 17 ;;
     ASSERT (V "ri$b" <=? V "ri" + 17 &&? V "ri" + 17 + 1 <=? V "ri$e") ;;
     "bd" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "bd" <? 8) (
      ("$a" ::= V "ri" + 17 ;;
       ASSERT (V "ri$b" <=? V "ri" + 17 &&? V "ri" + 17 + 1 <=? V "ri$e") ;;
       "bd" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "bd" ==? 1) (
        "sh" ::= 7 - BV.band 32 (BV.add 32 (V "w") 7) 7 ;;
        ("sp" ::= V "row" + BV.lshr 32 (BV.sub 32 (V "w") 1) 3 ;;
         "sp$b" ::= V "row$b" ;;
         "sp$e" ::= V "row$e") ;;
        ("dp" ::= V "row" + (V "w" - 1) ;;
         "dp$b" ::= V "row$b" ;;
         "dp$e" ::= V "row$e") ;;
        "i" ::= 0 ;;
        WHILE (V "i" <? V "w") (
          ("$a" ::= V "sp" + 0 ;;
           ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          "v" ::= BV.band 32 (BV.lshr 32 (V "x") (V "sh")) 1 ;;
          IF (V "v" !=? 0) (
            "$v" ::= 1 ;;
            "$a" ::= V "dp" + 0 ;;
            ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) (
            "$v" ::= 0 ;;
            "$a" ::= V "dp" + 0 ;;
            ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
          IF (V "sh" ==? 7) (
            "sh" ::= 0 ;;
            ("sp" ::= V "sp" + -1 ;;
             "sp$b" ::= V "sp$b" ;;
             "sp$e" ::= V "sp$e") ;;
            SKIP) (
            "sh" ::= V "sh" + 1) ;;
          ("dp" ::= V "dp" + -1 ;;
           "dp$b" ::= V "dp$b" ;;
           "dp$e" ::= V "dp$e") ;;
          "i" ::= V "i" + 1)) (
        IF (V "bd" ==? 2) (
          "sh" ::= BV.shl 32 (BV.sub 32 3 (BV.band 32 (BV.add 32 (V "w") 3) 3)) 1 ;;
          ("sp" ::= V "row" + BV.lshr 32 (BV.sub 32 (V "w") 1) 2 ;;
           "sp$b" ::= V "row$b" ;;
           "sp$e" ::= V "row$e") ;;
          ("dp" ::= V "row" + (V "w" - 1) ;;
           "dp$b" ::= V "row$b" ;;
           "dp$e" ::= V "row$e") ;;
          "i" ::= 0 ;;
          WHILE (V "i" <? V "w") (
            ("$a" ::= V "sp" + 0 ;;
             ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * 0) ;;
            "v" ::= BV.band 32 (BV.lshr 32 (V "x") (V "sh")) 3 ;;
            ("$v" ::= V "v" ;;
             "$a" ::= V "dp" + 0 ;;
             ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            IF (V "sh" ==? 6) (
              "sh" ::= 0 ;;
              ("sp" ::= V "sp" + -1 ;;
               "sp$b" ::= V "sp$b" ;;
               "sp$e" ::= V "sp$e") ;;
              SKIP) (
              "sh" ::= V "sh" + 2) ;;
            ("dp" ::= V "dp" + -1 ;;
             "dp$b" ::= V "dp$b" ;;
             "dp$e" ::= V "dp$e") ;;
            "i" ::= V "i" + 1)) (
          WHEN (V "bd" ==? 4) (
            "sh" ::= BV.shl 32 (BV.band 32 (V "w") 1) 2 ;;
            ("sp" ::= V "row" + BV.lshr 32 (BV.sub 32 (V "w") 1) 1 ;;
             "sp$b" ::= V "row$b" ;;
             "sp$e" ::= V "row$e") ;;
            ("dp" ::= V "row" + (V "w" - 1) ;;
             "dp$b" ::= V "row$b" ;;
             "dp$e" ::= V "row$e") ;;
            "i" ::= 0 ;;
            WHILE (V "i" <? V "w") (
              ("$a" ::= V "sp" + 0 ;;
               ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
               "x" ::= A "mem" (V "$a") + 256 * 0) ;;
              "v" ::= BV.band 32 (BV.lshr 32 (V "x") (V "sh")) 15 ;;
              ("$v" ::= V "v" ;;
               "$a" ::= V "dp" + 0 ;;
               ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              IF (V "sh" ==? 4) (
                "sh" ::= 0 ;;
                ("sp" ::= V "sp" + -1 ;;
                 "sp$b" ::= V "sp$b" ;;
                 "sp$e" ::= V "sp$e") ;;
                SKIP) (
                "sh" ::= V "sh" + 4) ;;
              ("dp" ::= V "dp" + -1 ;;
               "dp$b" ::= V "dp$b" ;;
               "dp$e" ::= V "dp$e") ;;
              "i" ::= V "i" + 1)))) ;;
      ("$v" ::= 8 ;;
       "$a" ::= V "ri" + 17 ;;
       ASSERT (V "ri$b" <=? V "ri" + 17 &&? V "ri" + 17 + 1 <=? V "ri$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      ("$v" ::= 8 ;;
       "$a" ::= V "ri" + 19 ;;
       ASSERT (V "ri$b" <=? V "ri" + 19 &&? V "ri" + 19 + 1 <=? V "ri$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "$v" ::= V "w" ;;
      "$a" ::= V "ri" + 8 ;;
      ASSERT (V "ri$b" <=? V "ri" + 8 &&? V "ri" + 8 + 8 <=? V "ri$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
    ("$a" ::= V "ri" + 17 ;;
     ASSERT (V "ri$b" <=? V "ri" + 17 &&? V "ri" + 17 + 1 <=? V "ri$e") ;;
     "bd" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "bd" ==? 8) (
      IF (V "nt" >? 0) (
        ("sp" ::= V "row" + (V "w" - 1) ;;
         "sp$b" ::= V "row$b" ;;
         "sp$e" ::= V "row$e") ;;
        ("dp" ::= V "row" + (V "w" * 4 - 1) ;;
         "dp$b" ::= V "row$b" ;;
         "dp$e" ::= V "row$e") ;;
        "i" ::= 0 ;;
        WHILE (V "i" <? V "w") (
          ("$a" ::= V "sp" + 0 ;;
           ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "nt" <=? V "x") (
            ("$v" ::= 255 ;;
             "$a" ::= V "dp" + 0 ;;
             ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "dp" ::= V "dp" + -1 ;;
            "dp$b" ::= V "dp$b" ;;
            "dp$e" ::= V "dp$e") (
            ("$a" ::= V "sp" + 0 ;;
             ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$a" ::= V "tr" + V "x" ;;
             ASSERT (V "tr$b" <=? V "tr" + V "x" &&? V "tr" + V "x" + 1 <=? V "tr$e") ;;
             "v" ::= A "mem" (V "$a") + 256 * 0) ;;
            ("$v" ::= V "v" ;;
             "$a" ::= V "dp" + 0 ;;
             ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            "dp" ::= V "dp" + -1 ;;
            "dp$b" ::= V "dp$b" ;;
            "dp$e" ::= V "dp$e") ;;
          ("$a" ::= V "sp" + 0 ;;
           ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "pal" + (3 * V "x" + 2) ;;
           ASSERT (V "pal$b" <=? V "pal" + (3 * V "x" + 2) &&? V "pal" + (3 * V "x" + 2) + 1 <=? V "pal$e") ;;
           "v" ::= A "mem" (V "$a") + 256 * 0) ;;
          (("$v" ::= V "v" ;;
            "$a" ::= V "dp" + 0 ;;
            ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "dp" ::= V "dp" + -1 ;;
           "dp$b" ::= V "dp$b" ;;
           "dp$e" ::= V "dp$e") ;;
          ("$a" ::= V "sp" + 0 ;;
           ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "pal" + (3 * V "x" + 1) ;;
           ASSERT (V "pal$b" <=? V "pal" + (3 * V "x" + 1) &&? V "pal" + (3 * V "x" + 1) + 1 <=? V "pal$e") ;;
           "v" ::= A "mem" (V "$a") + 256 * 0) ;;
          (("$v" ::= V "v" ;;
            "$a" ::= V "dp" + 0 ;;
            ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "dp" ::= V "dp" + -1 ;;
           "dp$b" ::= V "dp$b" ;;
           "dp$e" ::= V "dp$e") ;;
          ("$a" ::= V "sp" + 0 ;;
           ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "pal" + 3 * V "x" ;;
           ASSERT (V "pal$b" <=? V "pal" + 3 * V "x" &&? V "pal" + 3 * V "x" + 1 <=? V "pal$e") ;;
           "v" ::= A "mem" (V "$a") + 256 * 0) ;;
          (("$v" ::= V "v" ;;
            "$a" ::= V "dp" + 0 ;;
            ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "dp" ::= V "dp" + -1 ;;
           "dp$b" ::= V "dp$b" ;;
           "dp$e" ::= V "dp$e") ;;
          ("sp" ::= V "sp" + -1 ;;
           "sp$b" ::= V "sp$b" ;;
           "sp$e" ::= V "sp$e") ;;
          "i" ::= V "i" + 1) ;;
        ("$v" ::= 8 ;;
         "$a" ::= V "ri" + 17 ;;
         ASSERT (V "ri$b" <=? V "ri" + 17 &&? V "ri" + 17 + 1 <=? V "ri$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 32 ;;
         "$a" ::= V "ri" + 19 ;;
         ASSERT (V "ri$b" <=? V "ri" + 19 &&? V "ri" + 19 + 1 <=? V "ri$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= BV.mul 64 (V "w") 4 ;;
         "$a" ::= V "ri" + 8 ;;
         ASSERT (V "ri$b" <=? V "ri" + 8 &&? V "ri" + 8 + 8 <=? V "ri$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        ("$v" ::= 6 ;;
         "$a" ::= V "ri" + 16 ;;
         ASSERT (V "ri$b" <=? V "ri" + 16 &&? V "ri" + 16 + 1 <=? V "ri$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "$v" ::= 4 ;;
        "$a" ::= V "ri" + 18 ;;
        ASSERT (V "ri$b" <=? V "ri" + 18 &&? V "ri" + 18 + 1 <=? V "ri$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP) (
        ("sp" ::= V "row" + (V "w" - 1) ;;
         "sp$b" ::= V "row$b" ;;
         "sp$e" ::= V "row$e") ;;
        ("dp" ::= V "row" + (V "w" * 3 - 1) ;;
         "dp$b" ::= V "row$b" ;;
         "dp$e" ::= V "row$e") ;;
        "i" ::= 0 ;;
        WHILE (V "i" <? V "w") (
          ("$a" ::= V "sp" + 0 ;;
           ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "pal" + (3 * V "x" + 2) ;;
           ASSERT (V "pal$b" <=? V "pal" + (3 * V "x" + 2) &&? V "pal" + (3 * V "x" + 2) + 1 <=? V "pal$e") ;;
           "v" ::= A "mem" (V "$a") + 256 * 0) ;;
          (("$v" ::= V "v" ;;
            "$a" ::= V "dp" + 0 ;;
            ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "dp" ::= V "dp" + -1 ;;
           "dp$b" ::= V "dp$b" ;;
           "dp$e" ::= V "dp$e") ;;
          ("$a" ::= V "sp" + 0 ;;
           ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "pal" + (3 * V "x" + 1) ;;
           ASSERT (V "pal$b" <=? V "pal" + (3 * V "x" + 1) &&? V "pal" + (3 * V "x" + 1) + 1 <=? V "pal$e") ;;
           "v" ::= A "mem" (V "$a") + 256 * 0) ;;
          (("$v" ::= V "v" ;;
            "$a" ::= V "dp" + 0 ;;
            ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "dp" ::= V "dp" + -1 ;;
           "dp$b" ::= V "dp$b" ;;
           "dp$e" ::= V "dp$e") ;;
          ("$a" ::= V "sp" + 0 ;;
           ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          ("$a" ::= V "pal" + 3 * V "x" ;;
           ASSERT (V "pal$b" <=? V "pal" + 3 * V "x" &&? V "pal" + 3 * V "x" + 1 <=? V "pal$e") ;;
           "v" ::= A "mem" (V "$a") + 256 * 0) ;;
          (("$v" ::= V "v" ;;
            "$a" ::= V "dp" + 0 ;;
            ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           "dp" ::= V "dp" + -1 ;;
           "dp$b" ::= V "dp$b" ;;
           "dp$e" ::= V "dp$e") ;;
          ("sp" ::= V "sp" + -1 ;;
           "sp$b" ::= V "sp$b" ;;
           "sp$e" ::= V "sp$e") ;;
          "i" ::= V "i" + 1) ;;
        ("$v" ::= 8 ;;
         "$a" ::= V "ri" + 17 ;;
         ASSERT (V "ri$b" <=? V "ri" + 17 &&? V "ri" + 17 + 1 <=? V "ri$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= 24 ;;
         "$a" ::= V "ri" + 19 ;;
         ASSERT (V "ri$b" <=? V "ri" + 19 &&? V "ri" + 19 + 1 <=? V "ri$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        ("$v" ::= BV.mul 64 (V "w") 3 ;;
         "$a" ::= V "ri" + 8 ;;
         ASSERT (V "ri$b" <=? V "ri" + 8 &&? V "ri" + 8 + 8 <=? V "ri$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        ("$v" ::= 2 ;;
         "$a" ::= V "ri" + 16 ;;
         ASSERT (V "ri$b" <=? V "ri" + 16 &&? V "ri" + 16 + 1 <=? V "ri$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "$v" ::= 3 ;;
        "$a" ::= V "ri" + 18 ;;
        ASSERT (V "ri$b" <=? V "ri" + 18 &&? V "ri" + 18 + 1 <=? V "ri$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        SKIP)))

def mk_descBody : Cmd :=
  CALL "malloc" [24] ;;
  ("d" ::= G "ret_malloc" + 0 ;;
   "d$b" ::= G "ret_malloc$b" ;;
   "d$e" ::= G "ret_malloc$e") ;;
  WHEN (V "d" ==? 0) (
    (G "ret_mk_desc" ::= 0 ;;
     G "ret_mk_desc$b" ::= 0 ;;
     G "ret_mk_desc$e" ::= 0) ;;
    RET) ;;
  ("$v" ::= V "w" ;;
   "$a" ::= V "d" + 0 ;;
   ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 4 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "ct" ;;
   "$a" ::= V "d" + 16 ;;
   ASSERT (V "d$b" <=? V "d" + 16 &&? V "d" + 16 + 1 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= V "bd" ;;
   "$a" ::= V "d" + 17 ;;
   ASSERT (V "d$b" <=? V "d" + 17 &&? V "d" + 17 + 1 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  IF (V "ct" ==? 2) (
    "ch" ::= 3) (
    IF (V "ct" ==? 4) ("ch" ::= 2) (IF (V "ct" ==? 6) ("ch" ::= 4) ("ch" ::= 1))) ;;
  ("$v" ::= V "ch" ;;
   "$a" ::= V "d" + 18 ;;
   ASSERT (V "d$b" <=? V "d" + 18 &&? V "d" + 18 + 1 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "pd" ::= BV.cast 8 (V "bd" * V "ch") ;;
  ("$v" ::= V "pd" ;;
   "$a" ::= V "d" + 19 ;;
   ASSERT (V "d$b" <=? V "d" + 19 &&? V "d" + 19 + 1 <=? V "d$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  IF (V "pd" >=? 8) ("rb" ::= V "w" * (V "pd" / 8)) ("rb" ::= (V "w" * V "pd" + 7) / 8) ;;
  ("$v" ::= V "rb" ;;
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
  (G "ret_mk_desc" ::= V "d" + 0 ;;
   G "ret_mk_desc$b" ::= V "d$b" ;;
   G "ret_mk_desc$e" ::= V "d$e") ;;
  RET

def mk_lineBody : Cmd :=
  CALL "malloc" [V "size"] ;;
  ("b" ::= G "ret_malloc" + 0 ;;
   "b$b" ::= G "ret_malloc$b" ;;
   "b$e" ::= G "ret_malloc$e") ;;
  WHEN (V "b" ==? 0) (
    (G "ret_mk_line" ::= 0 ;;
     G "ret_mk_line$b" ::= 0 ;;
     G "ret_mk_line$e" ::= 0) ;;
    RET) ;;
  CALL "memset" [V "b" + 0, V "b$b", V "b$e", 42, V "size"] ;;
  IF (V "k" <? V "rb") ("c" ::= V "k") ("c" ::= V "rb") ;;
  CALL "memcpy" [V "b" + 0, V "b$b", V "b$e", V "p" + 0, V "p$b", V "p$e", V "c"] ;;
  (G "ret_mk_line" ::= V "b" + 0 ;;
   G "ret_mk_line$b" ::= V "b$b" ;;
   G "ret_mk_line$e" ::= V "b$e") ;;
  RET

def mk_ctxBody : Cmd :=
  CALL "calloc" [1, 1232] ;;
  ("c" ::= G "ret_calloc" + 0 ;;
   "c$b" ::= G "ret_calloc$b" ;;
   "c$e" ::= G "ret_calloc$e") ;;
  WHEN (V "c" ==? 0) (
    (G "ret_mk_ctx" ::= 0 ;;
     G "ret_mk_ctx$b" ::= 0 ;;
     G "ret_mk_ctx$e" ::= 0) ;;
    RET) ;;
  ("f" ::= 1 ;;
   "f$b" ::= 0 ;;
   "f$e" ::= 0) ;;
  ("$v" ::= V "f" ;;
   "$a" ::= V "c" + 232 ;;
   ASSERT (V "c$b" <=? V "c" + 232 &&? V "c" + 232 + 8 <=? V "c$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
   "mend"⟦V "$a"⟧ ::= V "f$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("f" ::= 2 ;;
   "f$b" ::= 0 ;;
   "f$e" ::= 0) ;;
  ("$v" ::= V "f" ;;
   "$a" ::= V "c" + 224 ;;
   ASSERT (V "c$b" <=? V "c" + 224 &&? V "c" + 224 + 8 <=? V "c$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "f$b" ;;
   "mend"⟦V "$a"⟧ ::= V "f$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  (G "ret_mk_ctx" ::= V "c" + 0 ;;
   G "ret_mk_ctx$b" ::= V "c$b" ;;
   G "ret_mk_ctx$e" ::= V "c$e") ;;
  RET

/-- Expanding an indexed line to color through its color table, in place
(`index_to_color`). The harness: a line of any valid kind and depth, a buffer of the larger of its length and 4 (with an
opacity table) or 3 bytes per pixel, a context (the library code, unused
by the routine), a color table of 256 three-byte entries (entry `i` sample `c`
= `(i * (3 + c) + p) & 0xff`), an opacity table of 256 bytes
(`(7 * i + p) & 0xff`) and its count `p >> 1` when `p` is odd, else 0. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_mk_desc" : GVar), ("ret_mk_desc$b" : GVar), ("ret_mk_desc$e" : GVar), ("ret_mk_line" : GVar), ("ret_mk_line$b" : GVar), ("ret_mk_line$e" : GVar), ("h_ri" : GVar), ("h_ri$b" : GVar), ("h_ri$e" : GVar), ("h_row" : GVar), ("h_row$b" : GVar), ("h_row$e" : GVar), ("h_prev" : GVar), ("h_prev$b" : GVar), ("h_prev$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_fmt" : GVar), ("h_w" : GVar), ("h_p" : GVar), ("h_ct" : GVar), ("h_bd" : GVar), ("h_ch" : GVar), ("h_rb" : GVar), ("h_sz" : GVar), ("h_t" : GVar), ("h_u" : GVar), ("h_r" : GVar), ("h_m" : GVar), ("ret_mk_ctx" : GVar), ("ret_mk_ctx$b" : GVar), ("ret_mk_ctx$e" : GVar), ("ret_mk_t8" : GVar), ("ret_mk_t8$b" : GVar), ("ret_mk_t8$e" : GVar), ("ret_mk_t16" : GVar), ("ret_mk_t16$b" : GVar), ("ret_mk_t16$e" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_ta" : GVar), ("h_ta$b" : GVar), ("h_ta$e" : GVar), ("h_tb" : GVar), ("h_tb$b" : GVar), ("h_tb$e" : GVar), ("h_tc" : GVar), ("h_tc$b" : GVar), ("h_tc$e" : GVar), ("h_td" : GVar), ("h_td$b" : GVar), ("h_td$e" : GVar), ("h_te" : GVar), ("h_te$b" : GVar), ("h_te$e" : GVar), ("h_tf" : GVar), ("h_tf$b" : GVar), ("h_tf$e" : GVar), ("h_sh" : GVar), ("g_jmp" : GVar)]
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
    (("main", proc [] ["x", "$a", "$v"] mainBody) : PName × Proc),
    (("index_to_color", proc ["pp", "pp$b", "pp$e", "ri", "ri$b", "ri$e", "row", "row$b", "row$e", "pal", "pal$b", "pal$e", "tr", "tr$b", "tr$e", "nt"] ["sp", "sp$b", "sp$e", "dp", "dp$b", "dp$e", "w", "ct", "bd", "sh", "i", "x", "v", "$a", "$v"] index_to_colorBody) : PName × Proc),
    (("mk_desc", proc ["ct", "bd", "w"] ["d", "d$b", "d$e", "ch", "pd", "rb", "$a", "$v"] mk_descBody) : PName × Proc),
    (("mk_line", proc ["size", "p", "p$b", "p$e", "k", "rb"] ["b", "b$b", "b$e", "c", "$a", "$v"] mk_lineBody) : PName × Proc),
    (("mk_ctx", proc [] ["c", "c$b", "c$e", "f", "f$b", "f$e", "$a", "$v"] mk_ctxBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `8192` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 8192 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T2034
