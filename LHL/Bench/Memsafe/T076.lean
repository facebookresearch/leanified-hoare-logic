/-
  memsafe benchmark `memsafe_076`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T076Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T076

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
  CALL "memchr" [G "$in" + 0, G "$in$b", G "$in$e", 0, G "$n"] ;;
  IF (G "ret_memchr" ==? 0) (
    G "h_noterm" ::= 1) (
    CALL "galloc" [4] ;;
    (G "g_seps" ::= G "ret_galloc" + 0 ;;
     G "g_seps$b" ::= G "ret_galloc$b" ;;
     G "g_seps$e" ::= G "ret_galloc$e") ;;
    ("$v" ::= 58 ;;
     "$a" ::= G "g_seps" + 0 ;;
     ASSERT (G "g_seps$b" <=? G "g_seps" + 0 &&? G "g_seps" + 0 + 1 <=? G "g_seps$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 46 ;;
     "$a" ::= G "g_seps" + 1 ;;
     ASSERT (G "g_seps$b" <=? G "g_seps" + 1 &&? G "g_seps" + 1 + 1 <=? G "g_seps$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    ("$v" ::= 45 ;;
     "$a" ::= G "g_seps" + 2 ;;
     ASSERT (G "g_seps$b" <=? G "g_seps" + 2 &&? G "g_seps" + 2 + 1 <=? G "g_seps$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    CALL "hw_from_text" [G "$in" + 0, G "$in$b", G "$in$e"] ;;
    G "h_e" ::= G "ret_hw_from_text" + 0 ;;
    G "h_e$b" ::= G "ret_hw_from_text$b" ;;
    G "h_e$e" ::= G "ret_hw_from_text$e")

def hw_from_textBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [6] ;;
   ("tmp" ::= G "ret_alloca" + 0 ;;
    "tmp$b" ::= G "ret_alloca$b" ;;
    "tmp$e" ::= G "ret_alloca$e") ;;
   CALL "hw_any_form" [V "s" + 0, V "s$b", V "s$e", V "tmp" + 0, V "tmp$b", V "tmp$e"] ;;
   WHEN (G "ret_hw_any_form" ==? 0) (
     (G "ret_hw_from_text" ::= 0 ;;
      G "ret_hw_from_text$b" ::= 0 ;;
      G "ret_hw_from_text$e" ::= 0) ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "malloc" [6] ;;
   ("e" ::= G "ret_malloc" + 0 ;;
    "e$b" ::= G "ret_malloc$b" ;;
    "e$e" ::= G "ret_malloc$e") ;;
   WHEN (V "e" ==? 0) (
     (G "ret_hw_from_text" ::= 0 ;;
      G "ret_hw_from_text$b" ::= 0 ;;
      G "ret_hw_from_text$e" ::= 0) ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "memcpy" [V "e" + 0, V "e$b", V "e$e", V "tmp" + 0, V "tmp$b", V "tmp$e", 6] ;;
   (G "ret_hw_from_text" ::= V "e" + 0 ;;
    G "ret_hw_from_text$b" ::= V "e$b" ;;
    G "ret_hw_from_text$e" ::= V "e$e") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def hw_any_formBody : Cmd :=
  WHEN (V "s" ==? 0) (
    G "ret_hw_any_form" ::= 0 ;;
    RET) ;;
  CALL "hw_plain12" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e"] ;;
  WHEN (G "ret_hw_plain12" !=? 0) (
    G "ret_hw_any_form" ::= 1 ;;
    RET) ;;
  CALL "hw_dotted3" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e"] ;;
  WHEN (G "ret_hw_dotted3" !=? 0) (
    G "ret_hw_any_form" ::= 1 ;;
    RET) ;;
  CALL "hw_sep6" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e"] ;;
  IF (G "ret_hw_sep6" !=? 0) (
    G "ret_hw_any_form" ::= 1 ;;
    RET) (
    G "ret_hw_any_form" ::= 0 ;;
    RET)

def hw_plain12Body : Cmd :=
  CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
  IF (G "ret_strlen" ==? 12) ("ok" ::= 1) ("ok" ::= 0) ;;
  WHEN (V "ok" ==? 1) (
    (((("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
      IF (V "hcx" >=? 48) (
        (("$a" ::= V "s" + 0 ;;
          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
        IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
        "ok" ::= 0)) ;;
     WHEN (V "ok" ==? 0) (
       ((("$a" ::= V "s" + 0 ;;
          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
        IF (V "hcx" >=? 65) (
          (("$a" ::= V "s" + 0 ;;
            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
          IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
          "ok" ::= 0)) ;;
       WHEN (V "ok" ==? 0) (
         (("$a" ::= V "s" + 0 ;;
           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
         IF (V "hcx" >=? 97) (
           (("$a" ::= V "s" + 0 ;;
             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
           IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
           "ok" ::= 0)))) ;;
    WHEN (V "ok" ==? 1) (
      (((("$a" ::= V "s" + 1 ;;
          ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
        IF (V "hcx" >=? 48) (
          (("$a" ::= V "s" + 1 ;;
            ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
          IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
          "ok" ::= 0)) ;;
       WHEN (V "ok" ==? 0) (
         ((("$a" ::= V "s" + 1 ;;
            ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
          IF (V "hcx" >=? 65) (
            (("$a" ::= V "s" + 1 ;;
              ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
            IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
            "ok" ::= 0)) ;;
         WHEN (V "ok" ==? 0) (
           (("$a" ::= V "s" + 1 ;;
             ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
           IF (V "hcx" >=? 97) (
             (("$a" ::= V "s" + 1 ;;
               ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
             IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
             "ok" ::= 0)))) ;;
      WHEN (V "ok" ==? 1) (
        (((("$a" ::= V "s" + 2 ;;
            ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
          IF (V "hcx" >=? 48) (
            (("$a" ::= V "s" + 2 ;;
              ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
            IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
            "ok" ::= 0)) ;;
         WHEN (V "ok" ==? 0) (
           ((("$a" ::= V "s" + 2 ;;
              ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
            IF (V "hcx" >=? 65) (
              (("$a" ::= V "s" + 2 ;;
                ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
              IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
              "ok" ::= 0)) ;;
           WHEN (V "ok" ==? 0) (
             (("$a" ::= V "s" + 2 ;;
               ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
             IF (V "hcx" >=? 97) (
               (("$a" ::= V "s" + 2 ;;
                 ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
               IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
               "ok" ::= 0)))) ;;
        WHEN (V "ok" ==? 1) (
          (((("$a" ::= V "s" + 3 ;;
              ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
            IF (V "hcx" >=? 48) (
              (("$a" ::= V "s" + 3 ;;
                ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
              IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
              "ok" ::= 0)) ;;
           WHEN (V "ok" ==? 0) (
             ((("$a" ::= V "s" + 3 ;;
                ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
              IF (V "hcx" >=? 65) (
                (("$a" ::= V "s" + 3 ;;
                  ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                "ok" ::= 0)) ;;
             WHEN (V "ok" ==? 0) (
               (("$a" ::= V "s" + 3 ;;
                 ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
               IF (V "hcx" >=? 97) (
                 (("$a" ::= V "s" + 3 ;;
                   ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                 IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                 "ok" ::= 0)))) ;;
          WHEN (V "ok" ==? 1) (
            (((("$a" ::= V "s" + 4 ;;
                ASSERT (V "s$b" <=? V "s" + 4 &&? V "s" + 4 + 1 <=? V "s$e") ;;
                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
              IF (V "hcx" >=? 48) (
                (("$a" ::= V "s" + 4 ;;
                  ASSERT (V "s$b" <=? V "s" + 4 &&? V "s" + 4 + 1 <=? V "s$e") ;;
                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                "ok" ::= 0)) ;;
             WHEN (V "ok" ==? 0) (
               ((("$a" ::= V "s" + 4 ;;
                  ASSERT (V "s$b" <=? V "s" + 4 &&? V "s" + 4 + 1 <=? V "s$e") ;;
                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                IF (V "hcx" >=? 65) (
                  (("$a" ::= V "s" + 4 ;;
                    ASSERT (V "s$b" <=? V "s" + 4 &&? V "s" + 4 + 1 <=? V "s$e") ;;
                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                  IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                  "ok" ::= 0)) ;;
               WHEN (V "ok" ==? 0) (
                 (("$a" ::= V "s" + 4 ;;
                   ASSERT (V "s$b" <=? V "s" + 4 &&? V "s" + 4 + 1 <=? V "s$e") ;;
                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                 IF (V "hcx" >=? 97) (
                   (("$a" ::= V "s" + 4 ;;
                     ASSERT (V "s$b" <=? V "s" + 4 &&? V "s" + 4 + 1 <=? V "s$e") ;;
                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                   IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                   "ok" ::= 0)))) ;;
            WHEN (V "ok" ==? 1) (
              (((("$a" ::= V "s" + 5 ;;
                  ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                IF (V "hcx" >=? 48) (
                  (("$a" ::= V "s" + 5 ;;
                    ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                  IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                  "ok" ::= 0)) ;;
               WHEN (V "ok" ==? 0) (
                 ((("$a" ::= V "s" + 5 ;;
                    ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                  IF (V "hcx" >=? 65) (
                    (("$a" ::= V "s" + 5 ;;
                      ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                    IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                    "ok" ::= 0)) ;;
                 WHEN (V "ok" ==? 0) (
                   (("$a" ::= V "s" + 5 ;;
                     ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                   IF (V "hcx" >=? 97) (
                     (("$a" ::= V "s" + 5 ;;
                       ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                     IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                     "ok" ::= 0)))) ;;
              WHEN (V "ok" ==? 1) (
                (((("$a" ::= V "s" + 6 ;;
                    ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                  IF (V "hcx" >=? 48) (
                    (("$a" ::= V "s" + 6 ;;
                      ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                    IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                    "ok" ::= 0)) ;;
                 WHEN (V "ok" ==? 0) (
                   ((("$a" ::= V "s" + 6 ;;
                      ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                    IF (V "hcx" >=? 65) (
                      (("$a" ::= V "s" + 6 ;;
                        ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                      IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                      "ok" ::= 0)) ;;
                   WHEN (V "ok" ==? 0) (
                     (("$a" ::= V "s" + 6 ;;
                       ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                     IF (V "hcx" >=? 97) (
                       (("$a" ::= V "s" + 6 ;;
                         ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                       IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                       "ok" ::= 0)))) ;;
                WHEN (V "ok" ==? 1) (
                  (((("$a" ::= V "s" + 7 ;;
                      ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                    IF (V "hcx" >=? 48) (
                      (("$a" ::= V "s" + 7 ;;
                        ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                      IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                      "ok" ::= 0)) ;;
                   WHEN (V "ok" ==? 0) (
                     ((("$a" ::= V "s" + 7 ;;
                        ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                      IF (V "hcx" >=? 65) (
                        (("$a" ::= V "s" + 7 ;;
                          ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                        IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                        "ok" ::= 0)) ;;
                     WHEN (V "ok" ==? 0) (
                       (("$a" ::= V "s" + 7 ;;
                         ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                       IF (V "hcx" >=? 97) (
                         (("$a" ::= V "s" + 7 ;;
                           ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                         IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                         "ok" ::= 0)))) ;;
                  WHEN (V "ok" ==? 1) (
                    (((("$a" ::= V "s" + 8 ;;
                        ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                      IF (V "hcx" >=? 48) (
                        (("$a" ::= V "s" + 8 ;;
                          ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                        IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                        "ok" ::= 0)) ;;
                     WHEN (V "ok" ==? 0) (
                       ((("$a" ::= V "s" + 8 ;;
                          ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                        IF (V "hcx" >=? 65) (
                          (("$a" ::= V "s" + 8 ;;
                            ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                          IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                          "ok" ::= 0)) ;;
                       WHEN (V "ok" ==? 0) (
                         (("$a" ::= V "s" + 8 ;;
                           ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                         IF (V "hcx" >=? 97) (
                           (("$a" ::= V "s" + 8 ;;
                             ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                           IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                           "ok" ::= 0)))) ;;
                    WHEN (V "ok" ==? 1) (
                      (((("$a" ::= V "s" + 9 ;;
                          ASSERT (V "s$b" <=? V "s" + 9 &&? V "s" + 9 + 1 <=? V "s$e") ;;
                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                        IF (V "hcx" >=? 48) (
                          (("$a" ::= V "s" + 9 ;;
                            ASSERT (V "s$b" <=? V "s" + 9 &&? V "s" + 9 + 1 <=? V "s$e") ;;
                            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                          IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                          "ok" ::= 0)) ;;
                       WHEN (V "ok" ==? 0) (
                         ((("$a" ::= V "s" + 9 ;;
                            ASSERT (V "s$b" <=? V "s" + 9 &&? V "s" + 9 + 1 <=? V "s$e") ;;
                            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                          IF (V "hcx" >=? 65) (
                            (("$a" ::= V "s" + 9 ;;
                              ASSERT (V "s$b" <=? V "s" + 9 &&? V "s" + 9 + 1 <=? V "s$e") ;;
                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                            IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                            "ok" ::= 0)) ;;
                         WHEN (V "ok" ==? 0) (
                           (("$a" ::= V "s" + 9 ;;
                             ASSERT (V "s$b" <=? V "s" + 9 &&? V "s" + 9 + 1 <=? V "s$e") ;;
                             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                           IF (V "hcx" >=? 97) (
                             (("$a" ::= V "s" + 9 ;;
                               ASSERT (V "s$b" <=? V "s" + 9 &&? V "s" + 9 + 1 <=? V "s$e") ;;
                               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                             IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                             "ok" ::= 0)))) ;;
                      WHEN (V "ok" ==? 1) (
                        (((("$a" ::= V "s" + 10 ;;
                            ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                          IF (V "hcx" >=? 48) (
                            (("$a" ::= V "s" + 10 ;;
                              ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                            IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                            "ok" ::= 0)) ;;
                         WHEN (V "ok" ==? 0) (
                           ((("$a" ::= V "s" + 10 ;;
                              ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                            IF (V "hcx" >=? 65) (
                              (("$a" ::= V "s" + 10 ;;
                                ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                              IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                              "ok" ::= 0)) ;;
                           WHEN (V "ok" ==? 0) (
                             (("$a" ::= V "s" + 10 ;;
                               ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                             IF (V "hcx" >=? 97) (
                               (("$a" ::= V "s" + 10 ;;
                                 ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                               IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                               "ok" ::= 0)))) ;;
                        WHEN (V "ok" ==? 1) (
                          (((("$a" ::= V "s" + 11 ;;
                              ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                            IF (V "hcx" >=? 48) (
                              (("$a" ::= V "s" + 11 ;;
                                ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                              IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                              "ok" ::= 0)) ;;
                           WHEN (V "ok" ==? 0) (
                             ((("$a" ::= V "s" + 11 ;;
                                ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                              IF (V "hcx" >=? 65) (
                                (("$a" ::= V "s" + 11 ;;
                                  ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                                "ok" ::= 0)) ;;
                             WHEN (V "ok" ==? 0) (
                               (("$a" ::= V "s" + 11 ;;
                                 ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                               IF (V "hcx" >=? 97) (
                                 (("$a" ::= V "s" + 11 ;;
                                   ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                 IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                 "ok" ::= 0)))) ;;
                          SKIP)))))))))))) ;;
  WHEN (V "ok" ==? 1) (
    (("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 1 ;;
      ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 2 ;;
      ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 3 ;;
      ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 1 ;;
     ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 4 ;;
      ASSERT (V "s$b" <=? V "s" + 4 &&? V "s" + 4 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 5 ;;
      ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 2 ;;
     ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 6 ;;
      ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 7 ;;
      ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 3 ;;
     ASSERT (V "out$b" <=? V "out" + 3 &&? V "out" + 3 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 8 ;;
      ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 9 ;;
      ASSERT (V "s$b" <=? V "s" + 9 &&? V "s" + 9 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 4 ;;
     ASSERT (V "out$b" <=? V "out" + 4 &&? V "out" + 4 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 10 ;;
      ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 11 ;;
      ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 5 ;;
     ASSERT (V "out$b" <=? V "out" + 5 &&? V "out" + 5 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_hw_plain12" ::= 1 ;;
    RET) ;;
  G "ret_hw_plain12" ::= 0 ;;
  RET

def hw_dotted3Body : Cmd :=
  CALL "strlen" [V "s" + 0, V "s$b", V "s$e"] ;;
  IF (G "ret_strlen" ==? 14) ("ok" ::= 1) ("ok" ::= 0) ;;
  WHEN (V "ok" ==? 1) (
    (((("$a" ::= V "s" + 0 ;;
        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
      IF (V "hcx" >=? 48) (
        (("$a" ::= V "s" + 0 ;;
          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
        IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
        "ok" ::= 0)) ;;
     WHEN (V "ok" ==? 0) (
       ((("$a" ::= V "s" + 0 ;;
          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
        IF (V "hcx" >=? 65) (
          (("$a" ::= V "s" + 0 ;;
            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
          IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
          "ok" ::= 0)) ;;
       WHEN (V "ok" ==? 0) (
         (("$a" ::= V "s" + 0 ;;
           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
         IF (V "hcx" >=? 97) (
           (("$a" ::= V "s" + 0 ;;
             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
           IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
           "ok" ::= 0)))) ;;
    WHEN (V "ok" ==? 1) (
      (((("$a" ::= V "s" + 1 ;;
          ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
        IF (V "hcx" >=? 48) (
          (("$a" ::= V "s" + 1 ;;
            ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
          IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
          "ok" ::= 0)) ;;
       WHEN (V "ok" ==? 0) (
         ((("$a" ::= V "s" + 1 ;;
            ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
          IF (V "hcx" >=? 65) (
            (("$a" ::= V "s" + 1 ;;
              ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
            IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
            "ok" ::= 0)) ;;
         WHEN (V "ok" ==? 0) (
           (("$a" ::= V "s" + 1 ;;
             ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
           IF (V "hcx" >=? 97) (
             (("$a" ::= V "s" + 1 ;;
               ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
             IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
             "ok" ::= 0)))) ;;
      WHEN (V "ok" ==? 1) (
        (((("$a" ::= V "s" + 2 ;;
            ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
          IF (V "hcx" >=? 48) (
            (("$a" ::= V "s" + 2 ;;
              ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
            IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
            "ok" ::= 0)) ;;
         WHEN (V "ok" ==? 0) (
           ((("$a" ::= V "s" + 2 ;;
              ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
            IF (V "hcx" >=? 65) (
              (("$a" ::= V "s" + 2 ;;
                ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
              IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
              "ok" ::= 0)) ;;
           WHEN (V "ok" ==? 0) (
             (("$a" ::= V "s" + 2 ;;
               ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
             IF (V "hcx" >=? 97) (
               (("$a" ::= V "s" + 2 ;;
                 ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
               IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
               "ok" ::= 0)))) ;;
        WHEN (V "ok" ==? 1) (
          (((("$a" ::= V "s" + 3 ;;
              ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
            IF (V "hcx" >=? 48) (
              (("$a" ::= V "s" + 3 ;;
                ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
              IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
              "ok" ::= 0)) ;;
           WHEN (V "ok" ==? 0) (
             ((("$a" ::= V "s" + 3 ;;
                ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
              IF (V "hcx" >=? 65) (
                (("$a" ::= V "s" + 3 ;;
                  ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                "ok" ::= 0)) ;;
             WHEN (V "ok" ==? 0) (
               (("$a" ::= V "s" + 3 ;;
                 ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
               IF (V "hcx" >=? 97) (
                 (("$a" ::= V "s" + 3 ;;
                   ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                 IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                 "ok" ::= 0)))) ;;
          WHEN (V "ok" ==? 1) (
            ((("$a" ::= V "s" + 4 ;;
               ASSERT (V "s$b" <=? V "s" + 4 &&? V "s" + 4 + 1 <=? V "s$e") ;;
               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
             IF (V "c" ==? 46) ("ok" ::= 1) ("ok" ::= 0)) ;;
            WHEN (V "ok" ==? 1) (
              (((("$a" ::= V "s" + 5 ;;
                  ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                IF (V "hcx" >=? 48) (
                  (("$a" ::= V "s" + 5 ;;
                    ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                  IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                  "ok" ::= 0)) ;;
               WHEN (V "ok" ==? 0) (
                 ((("$a" ::= V "s" + 5 ;;
                    ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                  IF (V "hcx" >=? 65) (
                    (("$a" ::= V "s" + 5 ;;
                      ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                    IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                    "ok" ::= 0)) ;;
                 WHEN (V "ok" ==? 0) (
                   (("$a" ::= V "s" + 5 ;;
                     ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                   IF (V "hcx" >=? 97) (
                     (("$a" ::= V "s" + 5 ;;
                       ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                     IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                     "ok" ::= 0)))) ;;
              WHEN (V "ok" ==? 1) (
                (((("$a" ::= V "s" + 6 ;;
                    ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                  IF (V "hcx" >=? 48) (
                    (("$a" ::= V "s" + 6 ;;
                      ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                    IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                    "ok" ::= 0)) ;;
                 WHEN (V "ok" ==? 0) (
                   ((("$a" ::= V "s" + 6 ;;
                      ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                    IF (V "hcx" >=? 65) (
                      (("$a" ::= V "s" + 6 ;;
                        ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                      IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                      "ok" ::= 0)) ;;
                   WHEN (V "ok" ==? 0) (
                     (("$a" ::= V "s" + 6 ;;
                       ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                     IF (V "hcx" >=? 97) (
                       (("$a" ::= V "s" + 6 ;;
                         ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                       IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                       "ok" ::= 0)))) ;;
                WHEN (V "ok" ==? 1) (
                  (((("$a" ::= V "s" + 7 ;;
                      ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                    IF (V "hcx" >=? 48) (
                      (("$a" ::= V "s" + 7 ;;
                        ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                      IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                      "ok" ::= 0)) ;;
                   WHEN (V "ok" ==? 0) (
                     ((("$a" ::= V "s" + 7 ;;
                        ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                      IF (V "hcx" >=? 65) (
                        (("$a" ::= V "s" + 7 ;;
                          ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                        IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                        "ok" ::= 0)) ;;
                     WHEN (V "ok" ==? 0) (
                       (("$a" ::= V "s" + 7 ;;
                         ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                       IF (V "hcx" >=? 97) (
                         (("$a" ::= V "s" + 7 ;;
                           ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                         IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                         "ok" ::= 0)))) ;;
                  WHEN (V "ok" ==? 1) (
                    (((("$a" ::= V "s" + 8 ;;
                        ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                      IF (V "hcx" >=? 48) (
                        (("$a" ::= V "s" + 8 ;;
                          ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                        IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                        "ok" ::= 0)) ;;
                     WHEN (V "ok" ==? 0) (
                       ((("$a" ::= V "s" + 8 ;;
                          ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                        IF (V "hcx" >=? 65) (
                          (("$a" ::= V "s" + 8 ;;
                            ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                          IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                          "ok" ::= 0)) ;;
                       WHEN (V "ok" ==? 0) (
                         (("$a" ::= V "s" + 8 ;;
                           ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                         IF (V "hcx" >=? 97) (
                           (("$a" ::= V "s" + 8 ;;
                             ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
                             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                           IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                           "ok" ::= 0)))) ;;
                    WHEN (V "ok" ==? 1) (
                      ((("$a" ::= V "s" + 9 ;;
                         ASSERT (V "s$b" <=? V "s" + 9 &&? V "s" + 9 + 1 <=? V "s$e") ;;
                         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                       IF (V "c" ==? 46) ("ok" ::= 1) ("ok" ::= 0)) ;;
                      WHEN (V "ok" ==? 1) (
                        (((("$a" ::= V "s" + 10 ;;
                            ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                          IF (V "hcx" >=? 48) (
                            (("$a" ::= V "s" + 10 ;;
                              ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                            IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                            "ok" ::= 0)) ;;
                         WHEN (V "ok" ==? 0) (
                           ((("$a" ::= V "s" + 10 ;;
                              ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                            IF (V "hcx" >=? 65) (
                              (("$a" ::= V "s" + 10 ;;
                                ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                              IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                              "ok" ::= 0)) ;;
                           WHEN (V "ok" ==? 0) (
                             (("$a" ::= V "s" + 10 ;;
                               ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                             IF (V "hcx" >=? 97) (
                               (("$a" ::= V "s" + 10 ;;
                                 ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
                                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                               IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                               "ok" ::= 0)))) ;;
                        WHEN (V "ok" ==? 1) (
                          (((("$a" ::= V "s" + 11 ;;
                              ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                            IF (V "hcx" >=? 48) (
                              (("$a" ::= V "s" + 11 ;;
                                ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                              IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                              "ok" ::= 0)) ;;
                           WHEN (V "ok" ==? 0) (
                             ((("$a" ::= V "s" + 11 ;;
                                ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                              IF (V "hcx" >=? 65) (
                                (("$a" ::= V "s" + 11 ;;
                                  ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                                "ok" ::= 0)) ;;
                             WHEN (V "ok" ==? 0) (
                               (("$a" ::= V "s" + 11 ;;
                                 ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                               IF (V "hcx" >=? 97) (
                                 (("$a" ::= V "s" + 11 ;;
                                   ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
                                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                 IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                 "ok" ::= 0)))) ;;
                          WHEN (V "ok" ==? 1) (
                            (((("$a" ::= V "s" + 12 ;;
                                ASSERT (V "s$b" <=? V "s" + 12 &&? V "s" + 12 + 1 <=? V "s$e") ;;
                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                              IF (V "hcx" >=? 48) (
                                (("$a" ::= V "s" + 12 ;;
                                  ASSERT (V "s$b" <=? V "s" + 12 &&? V "s" + 12 + 1 <=? V "s$e") ;;
                                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                                "ok" ::= 0)) ;;
                             WHEN (V "ok" ==? 0) (
                               ((("$a" ::= V "s" + 12 ;;
                                  ASSERT (V "s$b" <=? V "s" + 12 &&? V "s" + 12 + 1 <=? V "s$e") ;;
                                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                IF (V "hcx" >=? 65) (
                                  (("$a" ::= V "s" + 12 ;;
                                    ASSERT (V "s$b" <=? V "s" + 12 &&? V "s" + 12 + 1 <=? V "s$e") ;;
                                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                  IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                                  "ok" ::= 0)) ;;
                               WHEN (V "ok" ==? 0) (
                                 (("$a" ::= V "s" + 12 ;;
                                   ASSERT (V "s$b" <=? V "s" + 12 &&? V "s" + 12 + 1 <=? V "s$e") ;;
                                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                 IF (V "hcx" >=? 97) (
                                   (("$a" ::= V "s" + 12 ;;
                                     ASSERT (V "s$b" <=? V "s" + 12 &&? V "s" + 12 + 1 <=? V "s$e") ;;
                                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                   IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                   "ok" ::= 0)))) ;;
                            WHEN (V "ok" ==? 1) (
                              (((("$a" ::= V "s" + 13 ;;
                                  ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
                                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                IF (V "hcx" >=? 48) (
                                  (("$a" ::= V "s" + 13 ;;
                                    ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
                                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                  IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                                  "ok" ::= 0)) ;;
                               WHEN (V "ok" ==? 0) (
                                 ((("$a" ::= V "s" + 13 ;;
                                    ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
                                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                  IF (V "hcx" >=? 65) (
                                    (("$a" ::= V "s" + 13 ;;
                                      ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
                                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                    IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                                    "ok" ::= 0)) ;;
                                 WHEN (V "ok" ==? 0) (
                                   (("$a" ::= V "s" + 13 ;;
                                     ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
                                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                   IF (V "hcx" >=? 97) (
                                     (("$a" ::= V "s" + 13 ;;
                                       ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
                                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                     IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                     "ok" ::= 0)))) ;;
                              SKIP)))))))))))))) ;;
  WHEN (V "ok" ==? 1) (
    (("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 1 ;;
      ASSERT (V "s$b" <=? V "s" + 1 &&? V "s" + 1 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 2 ;;
      ASSERT (V "s$b" <=? V "s" + 2 &&? V "s" + 2 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 3 ;;
      ASSERT (V "s$b" <=? V "s" + 3 &&? V "s" + 3 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 1 ;;
     ASSERT (V "out$b" <=? V "out" + 1 &&? V "out" + 1 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 5 ;;
      ASSERT (V "s$b" <=? V "s" + 5 &&? V "s" + 5 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 6 ;;
      ASSERT (V "s$b" <=? V "s" + 6 &&? V "s" + 6 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 2 ;;
     ASSERT (V "out$b" <=? V "out" + 2 &&? V "out" + 2 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 7 ;;
      ASSERT (V "s$b" <=? V "s" + 7 &&? V "s" + 7 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 8 ;;
      ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 3 ;;
     ASSERT (V "out$b" <=? V "out" + 3 &&? V "out" + 3 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 10 ;;
      ASSERT (V "s$b" <=? V "s" + 10 &&? V "s" + 10 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 11 ;;
      ASSERT (V "s$b" <=? V "s" + 11 &&? V "s" + 11 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 4 ;;
     ASSERT (V "out$b" <=? V "out" + 4 &&? V "out" + 4 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    (("$a" ::= V "s" + 12 ;;
      ASSERT (V "s$b" <=? V "s" + 12 &&? V "s" + 12 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "hi" ::= G "ret_hex_val" ;;
     ("$a" ::= V "s" + 13 ;;
      ASSERT (V "s$b" <=? V "s" + 13 &&? V "s" + 13 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     CALL "hex_val" [V "c"] ;;
     "$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
     "$a" ::= V "out" + 5 ;;
     ASSERT (V "out$b" <=? V "out" + 5 &&? V "out" + 5 + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_hw_dotted3" ::= 1 ;;
    RET) ;;
  G "ret_hw_dotted3" ::= 0 ;;
  RET

def hw_sep6Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("st" ::= 0 ;;
   CALL "alloca" [6] ;;
   ("buf" ::= G "ret_alloca" + 0 ;;
    "buf$b" ::= G "ret_alloca$b" ;;
    "buf$e" ::= G "ret_alloca$e") ;;
   (("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
   WHILE (V "c" !=? 0) (
     IF (V "st" ==? 0) (
       (((("$a" ::= V "s" + 0 ;;
           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
         IF (V "hcx" >=? 48) (
           (("$a" ::= V "s" + 0 ;;
             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
           IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
           "ok" ::= 0)) ;;
        WHEN (V "ok" ==? 0) (
          ((("$a" ::= V "s" + 0 ;;
             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
           IF (V "hcx" >=? 65) (
             (("$a" ::= V "s" + 0 ;;
               ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
             IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
             "ok" ::= 0)) ;;
          WHEN (V "ok" ==? 0) (
            (("$a" ::= V "s" + 0 ;;
              ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
            IF (V "hcx" >=? 97) (
              (("$a" ::= V "s" + 0 ;;
                ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
              IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
              "ok" ::= 0)))) ;;
       IF (V "ok" ==? 1) (
         ("$a" ::= V "s" + 0 ;;
          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         CALL "hex_val" [V "c"] ;;
         ("$v" ::= G "ret_hex_val" ;;
          "$a" ::= V "buf" + 0 ;;
          ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          SKIP) ;;
         "st" ::= 1) (
         G "ret_hw_sep6" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) (
       IF (V "st" ==? 1) (
         (("$a" ::= V "s" + 0 ;;
           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
           "c" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
         CALL "find_char" [G "g_seps" + 0, G "g_seps$b", G "g_seps$e", V "c"] ;;
         IF (G "ret_find_char" !=? 0) (
           (("$a" ::= V "s" + 0 ;;
             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
             "sep" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "sep" >=? 128) ("sep" ::= V "sep" - 256)) ;;
           "st" ::= 3) (
           (((("$a" ::= V "s" + 0 ;;
               ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
             IF (V "hcx" >=? 48) (
               (("$a" ::= V "s" + 0 ;;
                 ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
               IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
               "ok" ::= 0)) ;;
            WHEN (V "ok" ==? 0) (
              ((("$a" ::= V "s" + 0 ;;
                 ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
               IF (V "hcx" >=? 65) (
                 (("$a" ::= V "s" + 0 ;;
                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                 IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                 "ok" ::= 0)) ;;
              WHEN (V "ok" ==? 0) (
                (("$a" ::= V "s" + 0 ;;
                  ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                IF (V "hcx" >=? 97) (
                  (("$a" ::= V "s" + 0 ;;
                    ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                  IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                  "ok" ::= 0)))) ;;
           IF (V "ok" ==? 1) (
             ("$a" ::= V "buf" + 0 ;;
              ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
              "hi" ::= A "mem" (V "$a") + 256 * 0) ;;
             ("$a" ::= V "s" + 0 ;;
              ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
              "c" ::= A "mem" (V "$a") + 256 * 0) ;;
             CALL "hex_val" [V "c"] ;;
             ("$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
              "$a" ::= V "buf" + 0 ;;
              ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              SKIP) ;;
             "st" ::= 2) (
             G "ret_hw_sep6" ::= 0 ;;
             G "stk_top" ::= V "$sp" ;;
             RET))) (
         IF (V "st" ==? 2) (
           (("$a" ::= V "s" + 0 ;;
             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
           CALL "find_char" [G "g_seps" + 0, G "g_seps$b", G "g_seps$e", V "c"] ;;
           IF (G "ret_find_char" !=? 0) (
             (("$a" ::= V "s" + 0 ;;
               ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
               "sep" ::= A "mem" (V "$a") + 256 * 0) ;;
              WHEN (V "sep" >=? 128) ("sep" ::= V "sep" - 256)) ;;
             "st" ::= 3) (
             G "ret_hw_sep6" ::= 0 ;;
             G "stk_top" ::= V "$sp" ;;
             RET)) (
           IF (V "st" ==? 3) (
             (((("$a" ::= V "s" + 0 ;;
                 ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
               IF (V "hcx" >=? 48) (
                 (("$a" ::= V "s" + 0 ;;
                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                 IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                 "ok" ::= 0)) ;;
              WHEN (V "ok" ==? 0) (
                ((("$a" ::= V "s" + 0 ;;
                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                 IF (V "hcx" >=? 65) (
                   (("$a" ::= V "s" + 0 ;;
                     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                   IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                   "ok" ::= 0)) ;;
                WHEN (V "ok" ==? 0) (
                  (("$a" ::= V "s" + 0 ;;
                    ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                  IF (V "hcx" >=? 97) (
                    (("$a" ::= V "s" + 0 ;;
                      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                    IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                    "ok" ::= 0)))) ;;
             IF (V "ok" ==? 1) (
               ("$a" ::= V "s" + 0 ;;
                ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                "c" ::= A "mem" (V "$a") + 256 * 0) ;;
               CALL "hex_val" [V "c"] ;;
               ("$v" ::= G "ret_hex_val" ;;
                "$a" ::= V "buf" + 1 ;;
                ASSERT (V "buf$b" <=? V "buf" + 1 &&? V "buf" + 1 + 1 <=? V "buf$e") ;;
                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                SKIP) ;;
               "st" ::= 4) (
               G "ret_hw_sep6" ::= 0 ;;
               G "stk_top" ::= V "$sp" ;;
               RET)) (
             IF (V "st" ==? 4) (
               (("$a" ::= V "s" + 0 ;;
                 ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                 "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
               IF (V "c" ==? V "sep") (
                 "st" ::= 6) (
                 (((("$a" ::= V "s" + 0 ;;
                     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                   IF (V "hcx" >=? 48) (
                     (("$a" ::= V "s" + 0 ;;
                       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                     IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                     "ok" ::= 0)) ;;
                  WHEN (V "ok" ==? 0) (
                    ((("$a" ::= V "s" + 0 ;;
                       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                     IF (V "hcx" >=? 65) (
                       (("$a" ::= V "s" + 0 ;;
                         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                       IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                       "ok" ::= 0)) ;;
                    WHEN (V "ok" ==? 0) (
                      (("$a" ::= V "s" + 0 ;;
                        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                      IF (V "hcx" >=? 97) (
                        (("$a" ::= V "s" + 0 ;;
                          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                        IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                        "ok" ::= 0)))) ;;
                 IF (V "ok" ==? 1) (
                   ("$a" ::= V "buf" + 1 ;;
                    ASSERT (V "buf$b" <=? V "buf" + 1 &&? V "buf" + 1 + 1 <=? V "buf$e") ;;
                    "hi" ::= A "mem" (V "$a") + 256 * 0) ;;
                   ("$a" ::= V "s" + 0 ;;
                    ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                   CALL "hex_val" [V "c"] ;;
                   ("$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
                    "$a" ::= V "buf" + 1 ;;
                    ASSERT (V "buf$b" <=? V "buf" + 1 &&? V "buf" + 1 + 1 <=? V "buf$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    SKIP) ;;
                   "st" ::= 5) (
                   G "ret_hw_sep6" ::= 0 ;;
                   G "stk_top" ::= V "$sp" ;;
                   RET))) (
               IF (V "st" ==? 5) (
                 (("$a" ::= V "s" + 0 ;;
                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                  WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                 IF (V "c" ==? V "sep") (
                   "st" ::= 6) (
                   G "ret_hw_sep6" ::= 0 ;;
                   G "stk_top" ::= V "$sp" ;;
                   RET)) (
                 IF (V "st" ==? 6) (
                   (((("$a" ::= V "s" + 0 ;;
                       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                     IF (V "hcx" >=? 48) (
                       (("$a" ::= V "s" + 0 ;;
                         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                       IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                       "ok" ::= 0)) ;;
                    WHEN (V "ok" ==? 0) (
                      ((("$a" ::= V "s" + 0 ;;
                         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                       IF (V "hcx" >=? 65) (
                         (("$a" ::= V "s" + 0 ;;
                           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                         IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                         "ok" ::= 0)) ;;
                      WHEN (V "ok" ==? 0) (
                        (("$a" ::= V "s" + 0 ;;
                          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                        IF (V "hcx" >=? 97) (
                          (("$a" ::= V "s" + 0 ;;
                            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                          IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                          "ok" ::= 0)))) ;;
                   IF (V "ok" ==? 1) (
                     ("$a" ::= V "s" + 0 ;;
                      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                     CALL "hex_val" [V "c"] ;;
                     ("$v" ::= G "ret_hex_val" ;;
                      "$a" ::= V "buf" + 2 ;;
                      ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 1 <=? V "buf$e") ;;
                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                      SKIP) ;;
                     "st" ::= 7) (
                     G "ret_hw_sep6" ::= 0 ;;
                     G "stk_top" ::= V "$sp" ;;
                     RET)) (
                   IF (V "st" ==? 7) (
                     (("$a" ::= V "s" + 0 ;;
                       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                      WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                     IF (V "c" ==? V "sep") (
                       "st" ::= 9) (
                       (((("$a" ::= V "s" + 0 ;;
                           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                         IF (V "hcx" >=? 48) (
                           (("$a" ::= V "s" + 0 ;;
                             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                           IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                           "ok" ::= 0)) ;;
                        WHEN (V "ok" ==? 0) (
                          ((("$a" ::= V "s" + 0 ;;
                             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                           IF (V "hcx" >=? 65) (
                             (("$a" ::= V "s" + 0 ;;
                               ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                             IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                             "ok" ::= 0)) ;;
                          WHEN (V "ok" ==? 0) (
                            (("$a" ::= V "s" + 0 ;;
                              ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                            IF (V "hcx" >=? 97) (
                              (("$a" ::= V "s" + 0 ;;
                                ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                              IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                              "ok" ::= 0)))) ;;
                       IF (V "ok" ==? 1) (
                         ("$a" ::= V "buf" + 2 ;;
                          ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 1 <=? V "buf$e") ;;
                          "hi" ::= A "mem" (V "$a") + 256 * 0) ;;
                         ("$a" ::= V "s" + 0 ;;
                          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                         CALL "hex_val" [V "c"] ;;
                         ("$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
                          "$a" ::= V "buf" + 2 ;;
                          ASSERT (V "buf$b" <=? V "buf" + 2 &&? V "buf" + 2 + 1 <=? V "buf$e") ;;
                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                          SKIP) ;;
                         "st" ::= 8) (
                         G "ret_hw_sep6" ::= 0 ;;
                         G "stk_top" ::= V "$sp" ;;
                         RET))) (
                     IF (V "st" ==? 8) (
                       (("$a" ::= V "s" + 0 ;;
                         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                         "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                        WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                       IF (V "c" ==? V "sep") (
                         "st" ::= 9) (
                         G "ret_hw_sep6" ::= 0 ;;
                         G "stk_top" ::= V "$sp" ;;
                         RET)) (
                       IF (V "st" ==? 9) (
                         (((("$a" ::= V "s" + 0 ;;
                             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                           IF (V "hcx" >=? 48) (
                             (("$a" ::= V "s" + 0 ;;
                               ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                             IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                             "ok" ::= 0)) ;;
                          WHEN (V "ok" ==? 0) (
                            ((("$a" ::= V "s" + 0 ;;
                               ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                             IF (V "hcx" >=? 65) (
                               (("$a" ::= V "s" + 0 ;;
                                 ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                               IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                               "ok" ::= 0)) ;;
                            WHEN (V "ok" ==? 0) (
                              (("$a" ::= V "s" + 0 ;;
                                ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                              IF (V "hcx" >=? 97) (
                                (("$a" ::= V "s" + 0 ;;
                                  ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                  "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                 WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                "ok" ::= 0)))) ;;
                         IF (V "ok" ==? 1) (
                           ("$a" ::= V "s" + 0 ;;
                            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                            "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                           CALL "hex_val" [V "c"] ;;
                           ("$v" ::= G "ret_hex_val" ;;
                            "$a" ::= V "buf" + 3 ;;
                            ASSERT (V "buf$b" <=? V "buf" + 3 &&? V "buf" + 3 + 1 <=? V "buf$e") ;;
                            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                            SKIP) ;;
                           "st" ::= 10) (
                           G "ret_hw_sep6" ::= 0 ;;
                           G "stk_top" ::= V "$sp" ;;
                           RET)) (
                         IF (V "st" ==? 10) (
                           (("$a" ::= V "s" + 0 ;;
                             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                             "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                            WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                           IF (V "c" ==? V "sep") (
                             "st" ::= 12) (
                             (((("$a" ::= V "s" + 0 ;;
                                 ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                 "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                               IF (V "hcx" >=? 48) (
                                 (("$a" ::= V "s" + 0 ;;
                                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                 IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                                 "ok" ::= 0)) ;;
                              WHEN (V "ok" ==? 0) (
                                ((("$a" ::= V "s" + 0 ;;
                                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                 IF (V "hcx" >=? 65) (
                                   (("$a" ::= V "s" + 0 ;;
                                     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                   IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                                   "ok" ::= 0)) ;;
                                WHEN (V "ok" ==? 0) (
                                  (("$a" ::= V "s" + 0 ;;
                                    ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                    "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                   WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                  IF (V "hcx" >=? 97) (
                                    (("$a" ::= V "s" + 0 ;;
                                      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                    IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                    "ok" ::= 0)))) ;;
                             IF (V "ok" ==? 1) (
                               ("$a" ::= V "buf" + 3 ;;
                                ASSERT (V "buf$b" <=? V "buf" + 3 &&? V "buf" + 3 + 1 <=? V "buf$e") ;;
                                "hi" ::= A "mem" (V "$a") + 256 * 0) ;;
                               ("$a" ::= V "s" + 0 ;;
                                ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                               CALL "hex_val" [V "c"] ;;
                               ("$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
                                "$a" ::= V "buf" + 3 ;;
                                ASSERT (V "buf$b" <=? V "buf" + 3 &&? V "buf" + 3 + 1 <=? V "buf$e") ;;
                                "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                SKIP) ;;
                               "st" ::= 11) (
                               G "ret_hw_sep6" ::= 0 ;;
                               G "stk_top" ::= V "$sp" ;;
                               RET))) (
                           IF (V "st" ==? 11) (
                             (("$a" ::= V "s" + 0 ;;
                               ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                               "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                              WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                             IF (V "c" ==? V "sep") (
                               "st" ::= 12) (
                               G "ret_hw_sep6" ::= 0 ;;
                               G "stk_top" ::= V "$sp" ;;
                               RET)) (
                             IF (V "st" ==? 12) (
                               (((("$a" ::= V "s" + 0 ;;
                                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                   "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                  WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                 IF (V "hcx" >=? 48) (
                                   (("$a" ::= V "s" + 0 ;;
                                     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                   IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                                   "ok" ::= 0)) ;;
                                WHEN (V "ok" ==? 0) (
                                  ((("$a" ::= V "s" + 0 ;;
                                     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                     "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                    WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                   IF (V "hcx" >=? 65) (
                                     (("$a" ::= V "s" + 0 ;;
                                       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                     IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                                     "ok" ::= 0)) ;;
                                  WHEN (V "ok" ==? 0) (
                                    (("$a" ::= V "s" + 0 ;;
                                      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                      "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                     WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                    IF (V "hcx" >=? 97) (
                                      (("$a" ::= V "s" + 0 ;;
                                        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                        "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                       WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                      IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                      "ok" ::= 0)))) ;;
                               IF (V "ok" ==? 1) (
                                 ("$a" ::= V "s" + 0 ;;
                                  ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                  "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                                 CALL "hex_val" [V "c"] ;;
                                 ("$v" ::= G "ret_hex_val" ;;
                                  "$a" ::= V "buf" + 4 ;;
                                  ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 1 <=? V "buf$e") ;;
                                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                  SKIP) ;;
                                 "st" ::= 13) (
                                 G "ret_hw_sep6" ::= 0 ;;
                                 G "stk_top" ::= V "$sp" ;;
                                 RET)) (
                               IF (V "st" ==? 13) (
                                 (("$a" ::= V "s" + 0 ;;
                                   ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                                  WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                                 IF (V "c" ==? V "sep") (
                                   "st" ::= 15) (
                                   (((("$a" ::= V "s" + 0 ;;
                                       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                       "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                      WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                     IF (V "hcx" >=? 48) (
                                       (("$a" ::= V "s" + 0 ;;
                                         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                       IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                                       "ok" ::= 0)) ;;
                                    WHEN (V "ok" ==? 0) (
                                      ((("$a" ::= V "s" + 0 ;;
                                         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                       IF (V "hcx" >=? 65) (
                                         (("$a" ::= V "s" + 0 ;;
                                           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                         IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                                         "ok" ::= 0)) ;;
                                      WHEN (V "ok" ==? 0) (
                                        (("$a" ::= V "s" + 0 ;;
                                          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                          "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                         WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                        IF (V "hcx" >=? 97) (
                                          (("$a" ::= V "s" + 0 ;;
                                            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                          IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                          "ok" ::= 0)))) ;;
                                   IF (V "ok" ==? 1) (
                                     ("$a" ::= V "buf" + 4 ;;
                                      ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 1 <=? V "buf$e") ;;
                                      "hi" ::= A "mem" (V "$a") + 256 * 0) ;;
                                     ("$a" ::= V "s" + 0 ;;
                                      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                                     CALL "hex_val" [V "c"] ;;
                                     ("$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
                                      "$a" ::= V "buf" + 4 ;;
                                      ASSERT (V "buf$b" <=? V "buf" + 4 &&? V "buf" + 4 + 1 <=? V "buf$e") ;;
                                      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                      SKIP) ;;
                                     "st" ::= 14) (
                                     G "ret_hw_sep6" ::= 0 ;;
                                     G "stk_top" ::= V "$sp" ;;
                                     RET))) (
                                 IF (V "st" ==? 14) (
                                   (("$a" ::= V "s" + 0 ;;
                                     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                                    WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
                                   IF (V "c" ==? V "sep") (
                                     "st" ::= 15) (
                                     G "ret_hw_sep6" ::= 0 ;;
                                     G "stk_top" ::= V "$sp" ;;
                                     RET)) (
                                   IF (V "st" ==? 15) (
                                     (((("$a" ::= V "s" + 0 ;;
                                         ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                         "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                        WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                       IF (V "hcx" >=? 48) (
                                         (("$a" ::= V "s" + 0 ;;
                                           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                         IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                                         "ok" ::= 0)) ;;
                                      WHEN (V "ok" ==? 0) (
                                        ((("$a" ::= V "s" + 0 ;;
                                           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                         IF (V "hcx" >=? 65) (
                                           (("$a" ::= V "s" + 0 ;;
                                             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                           IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                                           "ok" ::= 0)) ;;
                                        WHEN (V "ok" ==? 0) (
                                          (("$a" ::= V "s" + 0 ;;
                                            ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                            "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                           WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                          IF (V "hcx" >=? 97) (
                                            (("$a" ::= V "s" + 0 ;;
                                              ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                            IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                            "ok" ::= 0)))) ;;
                                     IF (V "ok" ==? 1) (
                                       ("$a" ::= V "s" + 0 ;;
                                        ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                                       CALL "hex_val" [V "c"] ;;
                                       ("$v" ::= G "ret_hex_val" ;;
                                        "$a" ::= V "buf" + 5 ;;
                                        ASSERT (V "buf$b" <=? V "buf" + 5 &&? V "buf" + 5 + 1 <=? V "buf$e") ;;
                                        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                        SKIP) ;;
                                       "st" ::= 16) (
                                       G "ret_hw_sep6" ::= 0 ;;
                                       G "stk_top" ::= V "$sp" ;;
                                       RET)) (
                                     IF (V "st" ==? 16) (
                                       (((("$a" ::= V "s" + 0 ;;
                                           ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                           "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                          WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                         IF (V "hcx" >=? 48) (
                                           (("$a" ::= V "s" + 0 ;;
                                             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                           IF (V "hcx" <=? 57) ("ok" ::= 1) ("ok" ::= 0)) (
                                           "ok" ::= 0)) ;;
                                        WHEN (V "ok" ==? 0) (
                                          ((("$a" ::= V "s" + 0 ;;
                                             ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                             "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                            WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                           IF (V "hcx" >=? 65) (
                                             (("$a" ::= V "s" + 0 ;;
                                               ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                               "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                              WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                             IF (V "hcx" <=? 70) ("ok" ::= 1) ("ok" ::= 0)) (
                                             "ok" ::= 0)) ;;
                                          WHEN (V "ok" ==? 0) (
                                            (("$a" ::= V "s" + 0 ;;
                                              ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                              "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                             WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                            IF (V "hcx" >=? 97) (
                                              (("$a" ::= V "s" + 0 ;;
                                                ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                                "hcx" ::= A "mem" (V "$a") + 256 * 0) ;;
                                               WHEN (V "hcx" >=? 128) ("hcx" ::= V "hcx" - 256)) ;;
                                              IF (V "hcx" <=? 102) ("ok" ::= 1) ("ok" ::= 0)) (
                                              "ok" ::= 0)))) ;;
                                       IF (V "ok" ==? 1) (
                                         ("$a" ::= V "buf" + 5 ;;
                                          ASSERT (V "buf$b" <=? V "buf" + 5 &&? V "buf" + 5 + 1 <=? V "buf$e") ;;
                                          "hi" ::= A "mem" (V "$a") + 256 * 0) ;;
                                         ("$a" ::= V "s" + 0 ;;
                                          ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
                                          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
                                         CALL "hex_val" [V "c"] ;;
                                         ("$v" ::= BV.bor 32 (BV.shl 32 (V "hi") 4) (G "ret_hex_val") ;;
                                          "$a" ::= V "buf" + 5 ;;
                                          ASSERT (V "buf$b" <=? V "buf" + 5 &&? V "buf" + 5 + 1 <=? V "buf$e") ;;
                                          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                                          SKIP) ;;
                                         "st" ::= 17) (
                                         G "ret_hw_sep6" ::= 0 ;;
                                         G "stk_top" ::= V "$sp" ;;
                                         RET)) (
                                       WHEN (V "st" ==? 17) (
                                         G "ret_hw_sep6" ::= 0 ;;
                                         G "stk_top" ::= V "$sp" ;;
                                         RET)))))))))))))))))) ;;
     ("s" ::= V "s" + 1 ;;
      "s$b" ::= V "s$b" ;;
      "s$e" ::= V "s$e") ;;
     ("$a" ::= V "s" + 0 ;;
      ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 1 <=? V "s$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
   WHEN (V "st" ==? 16 ||? V "st" ==? 17) (
     CALL "memcpy" [V "out" + 0, V "out$b", V "out$e", V "buf" + 0, V "buf$b", V "buf$e", 6] ;;
     G "ret_hw_sep6" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   G "ret_hw_sep6" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def find_charBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  (G "ret_find_char" ::= 0 ;;
   G "ret_find_char$b" ::= 0 ;;
   G "ret_find_char$e" ::= 0) ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? BV.cast 8 (V "c")) (
      (G "ret_find_char" ::= V "s" + V "i" ;;
       G "ret_find_char$b" ::= V "s$b" ;;
       G "ret_find_char$e" ::= V "s$e") ;;
      "go" ::= 0) (
      IF (V "x" ==? 0) ("go" ::= 0) ("i" ::= BV.add 64 (V "i") 1)))

def hex_valBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57) (
    G "ret_hex_val" ::= BV.cast 8 (V "c" - 48) ;;
    RET) (
    IF (V "c" >=? 97 &&? V "c" <=? 102) (
      G "ret_hex_val" ::= BV.cast 8 (V "c" - 97 + 10) ;;
      RET) (
      G "ret_hex_val" ::= BV.cast 8 (V "c" - 65 + 10) ;;
      RET))

/-- A six-byte hardware identifier from text: `hw_from_text(s)` returns a fresh
6-byte buffer holding the identifier the string `s` spells, or NULL when `s`
is in none of the accepted forms (`hw_any_form`):

* `hw_plain12`: exactly 12 hexadecimal digits;
* `hw_dotted3`: three groups of 4 hexadecimal digits separated by `.`;
* `hw_sep6`: six groups of 1 or 2 hexadecimal digits, separated by one of
 `:`, `.`, `-`, the same separator throughout (a state machine over the
 characters, the bytes collected in a local 6-byte array).

Each form writes the 6 bytes to `out` only when it accepts. `find_char(s, c)`
returns a pointer to the first byte of the string `s` equal to `(char) c`
(the terminator counts), else NULL. The separator set is a global object
written by the harness. The input is the string up to its first NUL (no NUL:
not read). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_hw_from_text" : GVar), ("ret_hw_from_text$b" : GVar), ("ret_hw_from_text$e" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("g_seps" : GVar), ("g_seps$b" : GVar), ("g_seps$e" : GVar), ("h_e" : GVar), ("h_e$b" : GVar), ("h_e$e" : GVar), ("ret_hex_val" : GVar), ("ret_hw_any_form" : GVar), ("ret_hw_plain12" : GVar), ("ret_hw_dotted3" : GVar), ("ret_hw_sep6" : GVar), ("h_noterm" : GVar)]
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
    (("hw_from_text", proc ["s", "s$b", "s$e"] ["tmp", "tmp$b", "tmp$e", "e", "e$b", "e$e", "$a", "$v", "$sp"] hw_from_textBody) : PName × Proc),
    (("hw_any_form", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["$a", "$v"] hw_any_formBody) : PName × Proc),
    (("hw_plain12", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["ok", "c", "hi", "hcx", "$a", "$v"] hw_plain12Body) : PName × Proc),
    (("hw_dotted3", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["ok", "c", "hi", "hcx", "$a", "$v"] hw_dotted3Body) : PName × Proc),
    (("hw_sep6", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["st", "ok", "c", "hi", "sep", "buf", "buf$b", "buf$e", "hcx", "$a", "$v", "$sp"] hw_sep6Body) : PName × Proc),
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["i", "x", "go", "$a", "$v"] find_charBody) : PName × Proc),
    (("hex_val", proc ["c"] ["$a", "$v"] hex_valBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T076
