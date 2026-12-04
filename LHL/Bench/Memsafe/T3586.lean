/-
  memsafe benchmark `memsafe_3586`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T3586Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Libpng-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T3586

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
      (G "h_t" ::= G "h_p" % 7 ;;
       IF (G "h_t" <=? 1) (
         G "h_u" ::= 8) (
         IF (G "h_t" <=? 3) (
           G "h_u" ::= 4) (
           IF (G "h_t" <=? 5) (G "h_u" ::= 2) (G "h_u" ::= 1))) ;;
       IF (G "h_bd" * G "h_ch" >=? 8) (
         G "h_t" ::= G "h_w" * G "h_u" * (G "h_bd" * G "h_ch" / 8)) (
         G "h_t" ::= (G "h_w" * G "h_u" * (G "h_bd" * G "h_ch") + 7) / 8) ;;
       G "h_sz" ::= G "h_rb" ;;
       WHEN (G "h_sz" <? G "h_t") (G "h_sz" ::= G "h_t")) ;;
      CALL "mk_line" [G "h_sz", G "$in" + 3, G "$in$b", G "$in$e", G "$n" - 3, G "h_rb"] ;;
      (G "h_row" ::= G "ret_mk_line" + 0 ;;
       G "h_row$b" ::= G "ret_mk_line$b" ;;
       G "h_row$e" ::= G "ret_mk_line$e") ;;
      IF (G "h_row" ==? 0) (
        G "h_nomem" ::= 1) (
        (CALL "galloc" [7] ;;
         (G "g_inc" ::= G "ret_galloc" + 0 ;;
          G "g_inc$b" ::= G "ret_galloc$b" ;;
          G "g_inc$e" ::= G "ret_galloc$e") ;;
         ("$v" ::= 8 ;;
          "$a" ::= G "g_inc" + 0 ;;
          ASSERT (G "g_inc$b" <=? G "g_inc" + 0 &&? G "g_inc" + 0 + 1 <=? G "g_inc$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= 8 ;;
          "$a" ::= G "g_inc" + 1 ;;
          ASSERT (G "g_inc$b" <=? G "g_inc" + 1 &&? G "g_inc" + 1 + 1 <=? G "g_inc$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= 4 ;;
          "$a" ::= G "g_inc" + 2 ;;
          ASSERT (G "g_inc$b" <=? G "g_inc" + 2 &&? G "g_inc" + 2 + 1 <=? G "g_inc$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= 4 ;;
          "$a" ::= G "g_inc" + 3 ;;
          ASSERT (G "g_inc$b" <=? G "g_inc" + 3 &&? G "g_inc" + 3 + 1 <=? G "g_inc$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= 2 ;;
          "$a" ::= G "g_inc" + 4 ;;
          ASSERT (G "g_inc$b" <=? G "g_inc" + 4 &&? G "g_inc" + 4 + 1 <=? G "g_inc$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         ("$v" ::= 2 ;;
          "$a" ::= G "g_inc" + 5 ;;
          ASSERT (G "g_inc$b" <=? G "g_inc" + 5 &&? G "g_inc" + 5 + 1 <=? G "g_inc$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "$v" ::= 1 ;;
         "$a" ::= G "g_inc" + 6 ;;
         ASSERT (G "g_inc$b" <=? G "g_inc" + 6 &&? G "g_inc" + 6 + 1 <=? G "g_inc$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        IF (BV.band 32 (G "h_p") 128 !=? 0) (G "h_u" ::= 65536) (G "h_u" ::= 0) ;;
        CALL "round_spread" [G "h_ri" + 0, G "h_ri$b", G "h_ri$e", G "h_row" + 0, G "h_row$b", G "h_row$e", G "h_p" % 7, G "h_u"])))

def round_spreadBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  WHEN (V "row" !=? 0 &&? V "ri" !=? 0) (
    ("$a" ::= V "ri" + 0 ;;
     ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
     "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
    ("$a" ::= G "g_inc" + V "rd" ;;
     ASSERT (G "g_inc$b" <=? G "g_inc" + V "rd" &&? G "g_inc" + V "rd" + 1 <=? G "g_inc$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "fw" ::= BV.mul 32 (V "w") (V "x") ;;
    ("$a" ::= V "ri" + 19 ;;
     ASSERT (V "ri$b" <=? V "ri" + 19 &&? V "ri" + 19 + 1 <=? V "ri$e") ;;
     "pd" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "pd" ==? 1) (
      ("$a" ::= V "ri" + 0 ;;
       ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
       "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      ("sp" ::= V "row" + BV.lshr 32 (BV.sub 32 (V "w") 1) 3 ;;
       "sp$b" ::= V "row$b" ;;
       "sp$e" ::= V "row$e") ;;
      ("dp" ::= V "row" + BV.lshr 32 (BV.sub 32 (V "fw") 1) 3 ;;
       "dp$b" ::= V "row$b" ;;
       "dp$e" ::= V "row$e") ;;
      ("$a" ::= G "g_inc" + V "rd" ;;
       ASSERT (G "g_inc$b" <=? G "g_inc" + V "rd" &&? G "g_inc" + V "rd" + 1 <=? G "g_inc$e") ;;
       "js" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (BV.band 32 (V "tr") 65536 !=? 0) (
        ("$a" ::= V "ri" + 0 ;;
         ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "ss" ::= BV.shl 32 (BV.band 32 (BV.add 32 (V "w") 7) 7) 0 ;;
        "ds" ::= BV.shl 32 (BV.band 32 (BV.add 32 (V "fw") 7) 7) 0 ;;
        "s0" ::= 7 ;;
        "s1" ::= 0 ;;
        "si" ::= (Expr.lit (-1))) (
        ("$a" ::= V "ri" + 0 ;;
         ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        "ss" ::= BV.shl 32 (BV.sub 32 7 (BV.band 32 (BV.add 32 (V "w") 7) 7)) 0 ;;
        "ds" ::= BV.shl 32 (BV.sub 32 7 (BV.band 32 (BV.add 32 (V "fw") 7) 7)) 0 ;;
        "s0" ::= 0 ;;
        "s1" ::= 7 ;;
        "si" ::= 1) ;;
      "i" ::= 0 ;;
      ("$a" ::= V "ri" + 0 ;;
       ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
       "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHILE (V "i" <? V "w") (
        ("$a" ::= V "sp" + 0 ;;
         ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
         "x" ::= A "mem" (V "$a") + 256 * 0) ;;
        "v" ::= BV.band 32 (BV.lshr 32 (V "x") (V "ss")) 1 ;;
        "j" ::= 0 ;;
        WHILE (V "j" <? V "js") (
          ("$a" ::= V "dp" + 0 ;;
           ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          "t" ::= BV.band 32 (V "x") (BV.lshr 32 32639 (7 - V "ds")) ;;
          "t" ::= BV.bor 32 (V "t") (BV.shl 32 (V "v") (V "ds")) ;;
          ("$v" ::= BV.band 32 (V "t") 255 ;;
           "$a" ::= V "dp" + 0 ;;
           ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          IF (V "ds" ==? V "s1") (
            "ds" ::= V "s0" ;;
            "dp" ::= V "dp" + -1 ;;
            "dp$b" ::= V "dp$b" ;;
            "dp$e" ::= V "dp$e") (
            "ds" ::= BV.cast 32 (V "ds" + V "si")) ;;
          "j" ::= V "j" + 1) ;;
        IF (V "ss" ==? V "s1") (
          "ss" ::= V "s0" ;;
          "sp" ::= V "sp" + -1 ;;
          "sp$b" ::= V "sp$b" ;;
          "sp$e" ::= V "sp$e") (
          "ss" ::= BV.cast 32 (V "ss" + V "si")) ;;
        "i" ::= V "i" + 1 ;;
        "$a" ::= V "ri" + 0 ;;
        ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
        "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0))))) (
      IF (V "pd" ==? 2) (
        ("$a" ::= V "ri" + 0 ;;
         ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        ("sp" ::= V "row" + BV.lshr 32 (BV.sub 32 (V "w") 1) 2 ;;
         "sp$b" ::= V "row$b" ;;
         "sp$e" ::= V "row$e") ;;
        ("dp" ::= V "row" + BV.lshr 32 (BV.sub 32 (V "fw") 1) 2 ;;
         "dp$b" ::= V "row$b" ;;
         "dp$e" ::= V "row$e") ;;
        ("$a" ::= G "g_inc" + V "rd" ;;
         ASSERT (G "g_inc$b" <=? G "g_inc" + V "rd" &&? G "g_inc" + V "rd" + 1 <=? G "g_inc$e") ;;
         "js" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (BV.band 32 (V "tr") 65536 !=? 0) (
          ("$a" ::= V "ri" + 0 ;;
           ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          "ss" ::= BV.shl 32 (BV.band 32 (BV.add 32 (V "w") 3) 3) 1 ;;
          "ds" ::= BV.shl 32 (BV.band 32 (BV.add 32 (V "fw") 3) 3) 1 ;;
          "s0" ::= 6 ;;
          "s1" ::= 0 ;;
          "si" ::= (Expr.lit (-2))) (
          ("$a" ::= V "ri" + 0 ;;
           ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          "ss" ::= BV.shl 32 (BV.sub 32 3 (BV.band 32 (BV.add 32 (V "w") 3) 3)) 1 ;;
          "ds" ::= BV.shl 32 (BV.sub 32 3 (BV.band 32 (BV.add 32 (V "fw") 3) 3)) 1 ;;
          "s0" ::= 0 ;;
          "s1" ::= 6 ;;
          "si" ::= 2) ;;
        "i" ::= 0 ;;
        ("$a" ::= V "ri" + 0 ;;
         ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        WHILE (V "i" <? V "w") (
          ("$a" ::= V "sp" + 0 ;;
           ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
           "x" ::= A "mem" (V "$a") + 256 * 0) ;;
          "v" ::= BV.band 32 (BV.lshr 32 (V "x") (V "ss")) 3 ;;
          "j" ::= 0 ;;
          WHILE (V "j" <? V "js") (
            ("$a" ::= V "dp" + 0 ;;
             ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * 0) ;;
            "t" ::= BV.band 32 (V "x") (BV.lshr 32 16191 (6 - V "ds")) ;;
            "t" ::= BV.bor 32 (V "t") (BV.shl 32 (V "v") (V "ds")) ;;
            ("$v" ::= BV.band 32 (V "t") 255 ;;
             "$a" ::= V "dp" + 0 ;;
             ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             SKIP) ;;
            IF (V "ds" ==? V "s1") (
              "ds" ::= V "s0" ;;
              "dp" ::= V "dp" + -1 ;;
              "dp$b" ::= V "dp$b" ;;
              "dp$e" ::= V "dp$e") (
              "ds" ::= BV.cast 32 (V "ds" + V "si")) ;;
            "j" ::= V "j" + 1) ;;
          IF (V "ss" ==? V "s1") (
            "ss" ::= V "s0" ;;
            "sp" ::= V "sp" + -1 ;;
            "sp$b" ::= V "sp$b" ;;
            "sp$e" ::= V "sp$e") (
            "ss" ::= BV.cast 32 (V "ss" + V "si")) ;;
          "i" ::= V "i" + 1 ;;
          "$a" ::= V "ri" + 0 ;;
          ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
          "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0))))) (
        IF (V "pd" ==? 4) (
          ("$a" ::= V "ri" + 0 ;;
           ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          ("sp" ::= V "row" + BV.lshr 32 (BV.sub 32 (V "w") 1) 1 ;;
           "sp$b" ::= V "row$b" ;;
           "sp$e" ::= V "row$e") ;;
          ("dp" ::= V "row" + BV.lshr 32 (BV.sub 32 (V "fw") 1) 1 ;;
           "dp$b" ::= V "row$b" ;;
           "dp$e" ::= V "row$e") ;;
          ("$a" ::= G "g_inc" + V "rd" ;;
           ASSERT (G "g_inc$b" <=? G "g_inc" + V "rd" &&? G "g_inc" + V "rd" + 1 <=? G "g_inc$e") ;;
           "js" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (BV.band 32 (V "tr") 65536 !=? 0) (
            ("$a" ::= V "ri" + 0 ;;
             ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
             "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            "ss" ::= BV.shl 32 (BV.band 32 (BV.add 32 (V "w") 1) 1) 2 ;;
            "ds" ::= BV.shl 32 (BV.band 32 (BV.add 32 (V "fw") 1) 1) 2 ;;
            "s0" ::= 4 ;;
            "s1" ::= 0 ;;
            "si" ::= (Expr.lit (-4))) (
            ("$a" ::= V "ri" + 0 ;;
             ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
             "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
            "ss" ::= BV.shl 32 (BV.sub 32 1 (BV.band 32 (BV.add 32 (V "w") 1) 1)) 2 ;;
            "ds" ::= BV.shl 32 (BV.sub 32 1 (BV.band 32 (BV.add 32 (V "fw") 1) 1)) 2 ;;
            "s0" ::= 0 ;;
            "s1" ::= 4 ;;
            "si" ::= 4) ;;
          "i" ::= 0 ;;
          ("$a" ::= V "ri" + 0 ;;
           ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHILE (V "i" <? V "w") (
            ("$a" ::= V "sp" + 0 ;;
             ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 1 <=? V "sp$e") ;;
             "x" ::= A "mem" (V "$a") + 256 * 0) ;;
            "v" ::= BV.band 32 (BV.lshr 32 (V "x") (V "ss")) 15 ;;
            "j" ::= 0 ;;
            WHILE (V "j" <? V "js") (
              ("$a" ::= V "dp" + 0 ;;
               ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
               "x" ::= A "mem" (V "$a") + 256 * 0) ;;
              "t" ::= BV.band 32 (V "x") (BV.lshr 32 3855 (4 - V "ds")) ;;
              "t" ::= BV.bor 32 (V "t") (BV.shl 32 (V "v") (V "ds")) ;;
              ("$v" ::= BV.band 32 (V "t") 255 ;;
               "$a" ::= V "dp" + 0 ;;
               ASSERT (V "dp$b" <=? V "dp" + 0 &&? V "dp" + 0 + 1 <=? V "dp$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              IF (V "ds" ==? V "s1") (
                "ds" ::= V "s0" ;;
                "dp" ::= V "dp" + -1 ;;
                "dp$b" ::= V "dp$b" ;;
                "dp$e" ::= V "dp$e") (
                "ds" ::= BV.cast 32 (V "ds" + V "si")) ;;
              "j" ::= V "j" + 1) ;;
            IF (V "ss" ==? V "s1") (
              "ss" ::= V "s0" ;;
              "sp" ::= V "sp" + -1 ;;
              "sp$b" ::= V "sp$b" ;;
              "sp$e" ::= V "sp$e") (
              "ss" ::= BV.cast 32 (V "ss" + V "si")) ;;
            "i" ::= V "i" + 1 ;;
            "$a" ::= V "ri" + 0 ;;
            ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
            "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0))))) (
          ("$a" ::= V "ri" + 19 ;;
           ASSERT (V "ri$b" <=? V "ri" + 19 &&? V "ri" + 19 + 1 <=? V "ri$e") ;;
           "pb" ::= A "mem" (V "$a") + 256 * 0) ;;
          "pb" ::= BV.lshr 64 (V "pb") 3 ;;
          ("$a" ::= V "ri" + 0 ;;
           ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          ("sp" ::= V "row" + BV.mul 64 (BV.sub 32 (V "w") 1) (V "pb") ;;
           "sp$b" ::= V "row$b" ;;
           "sp$e" ::= V "row$e") ;;
          ("dp" ::= V "row" + BV.mul 64 (BV.sub 32 (V "fw") 1) (V "pb") ;;
           "dp$b" ::= V "row$b" ;;
           "dp$e" ::= V "row$e") ;;
          ("$a" ::= G "g_inc" + V "rd" ;;
           ASSERT (G "g_inc$b" <=? G "g_inc" + V "rd" &&? G "g_inc" + V "rd" + 1 <=? G "g_inc$e") ;;
           "js" ::= A "mem" (V "$a") + 256 * 0) ;;
          CALL "alloca" [8] ;;
          ("v8" ::= G "ret_alloca" + 0 ;;
           "v8$b" ::= G "ret_alloca$b" ;;
           "v8$e" ::= G "ret_alloca$e") ;;
          "i" ::= 0 ;;
          ("$a" ::= V "ri" + 0 ;;
           ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
          WHILE (V "i" <? V "w") (
            CALL "memcpy" [V "v8" + 0, V "v8$b", V "v8$e", V "sp" + 0, V "sp$b", V "sp$e", V "pb"] ;;
            "j" ::= 0 ;;
            WHILE (V "j" <? V "js") (
              CALL "memcpy" [V "dp" + 0, V "dp$b", V "dp$e", V "v8" + 0, V "v8$b", V "v8$e", V "pb"] ;;
              ("dp" ::= V "dp" + -V "pb" ;;
               "dp$b" ::= V "dp$b" ;;
               "dp$e" ::= V "dp$e") ;;
              "j" ::= V "j" + 1) ;;
            ("sp" ::= V "sp" + -V "pb" ;;
             "sp$b" ::= V "sp$b" ;;
             "sp$e" ::= V "sp$e") ;;
            "i" ::= V "i" + 1 ;;
            "$a" ::= V "ri" + 0 ;;
            ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
            "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0))))))) ;;
    ("$v" ::= V "fw" ;;
     "$a" ::= V "ri" + 0 ;;
     ASSERT (V "ri$b" <=? V "ri" + 0 &&? V "ri" + 0 + 4 <=? V "ri$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$a" ::= V "ri" + 19 ;;
     ASSERT (V "ri$b" <=? V "ri" + 19 &&? V "ri" + 19 + 1 <=? V "ri$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" >=? 8) (
      ("$a" ::= V "ri" + 19 ;;
       ASSERT (V "ri$b" <=? V "ri" + 19 &&? V "ri" + 19 + 1 <=? V "ri$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "k" ::= BV.mul 64 (V "fw") (BV.lshr 64 (V "x") 3)) (
      ("$a" ::= V "ri" + 19 ;;
       ASSERT (V "ri$b" <=? V "ri" + 19 &&? V "ri" + 19 + 1 <=? V "ri$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "k" ::= BV.lshr 64 (BV.add 64 (BV.mul 64 (V "fw") (V "x")) 7) 3) ;;
    "$v" ::= V "k" ;;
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
  G "stk_top" ::= V "$sp"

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

/-- Spreading the pixels of one pass of an interleaved image over a full line, in
place (`round_spread`), the step of each pass from a constant 7-byte table, a
global object the harness fills with its values (8, 8, 4, 4, 2, 2, 1). The
harness: a line of any valid kind and depth, a buffer
of the larger of its length and the length of `width * step` pixels, the pass
`p % 7`, and the flag "reversed packing" (bit 16) when `p & 0x80`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_mk_desc" : GVar), ("ret_mk_desc$b" : GVar), ("ret_mk_desc$e" : GVar), ("ret_mk_line" : GVar), ("ret_mk_line$b" : GVar), ("ret_mk_line$e" : GVar), ("h_ri" : GVar), ("h_ri$b" : GVar), ("h_ri$e" : GVar), ("h_row" : GVar), ("h_row$b" : GVar), ("h_row$e" : GVar), ("h_prev" : GVar), ("h_prev$b" : GVar), ("h_prev$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_fmt" : GVar), ("h_w" : GVar), ("h_p" : GVar), ("h_ct" : GVar), ("h_bd" : GVar), ("h_ch" : GVar), ("h_rb" : GVar), ("h_sz" : GVar), ("h_t" : GVar), ("h_u" : GVar), ("h_r" : GVar), ("h_m" : GVar), ("g_inc" : GVar), ("g_inc$b" : GVar), ("g_inc$e" : GVar)]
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
    ("main", proc [] ["x", "$a", "$v"] mainBody),
    ("round_spread", proc ["ri", "ri$b", "ri$e", "row", "row$b", "row$e", "rd", "tr"] [("sp" : Var), ("sp$b" : Var), ("sp$e" : Var), ("dp" : Var), ("dp$b" : Var), ("dp$e" : Var), ("v8" : Var), ("v8$b" : Var), ("v8$e" : Var), ("fw" : Var), ("w" : Var), ("pd" : Var), ("js" : Var), ("ss" : Var), ("ds" : Var), ("s0" : Var), ("s1" : Var), ("si" : Var), ("i" : Var), ("j" : Var), ("x" : Var), ("v" : Var), ("t" : Var), ("pb" : Var), ("k" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] round_spreadBody),
    ("mk_desc", proc ["ct", "bd", "w"] ["d", "d$b", "d$e", "ch", "pd", "rb", "$a", "$v"] mk_descBody),
    ("mk_line", proc ["size", "p", "p$b", "p$e", "k", "rb"] ["b", "b$b", "b$e", "c", "$a", "$v"] mk_lineBody)]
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

end LHL.Bench.Memsafe.T3586
