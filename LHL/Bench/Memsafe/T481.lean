/-
  memsafe benchmark `memsafe_481`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T481Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T481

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
  CALL "malloc" [16] ;;
  (G "h_out" ::= G "ret_malloc" + 0 ;;
   G "h_out$b" ::= G "ret_malloc$b" ;;
   G "h_out$e" ::= G "ret_malloc$e") ;;
  CALL "text_to_net" [G "h_out" + 0, G "h_out$b", G "h_out$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
  G "h_r" ::= G "ret_text_to_net"

def digit_valBody : Cmd :=
  WHEN (V "ch" >=? 48 &&? V "ch" <=? 57) (
    G "ret_digit_val" ::= V "ch" - 48 ;;
    RET) ;;
  "u" ::= BV.bor 32 (BV.cast 32 (V "ch")) 32 ;;
  WHEN (V "u" >=? 97 &&? V "u" <=? 102) (
    G "ret_digit_val" ::= BV.add 32 (BV.sub 32 (V "u") 97) 10 ;;
    RET) ;;
  G "ret_digit_val" ::= -1 ;;
  RET

def parse_quadBody : Cmd :=
  ("p" ::= V "src" + 0 ;;
   "p$b" ::= V "src$b" ;;
   "p$e" ::= V "src$e") ;;
  WHEN (V "src" ==? 0 ||? V "stop" ==? 0 ||? V "out" ==? 0 ||? V "stop" <=? V "src") (
    G "ret_parse_quad" ::= 0 ;;
    RET) ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? 4) (
    "val" ::= 0 ;;
    "nd" ::= 0 ;;
    "go" ::= 1 ;;
    WHILE (V "go" ==? 1) (
      IF (V "p" <? V "stop") (
        (("$a" ::= V "p" + 0 ;;
          ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
          "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
         WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
        IF (V "ch" >=? 48) (
          (("$a" ::= V "p" + 0 ;;
            ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
            "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
          IF (V "ch" <=? 57) (
            (("$a" ::= V "p" + 0 ;;
              ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
              "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
             WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
            ("p" ::= V "p" + 1 ;;
             "p$b" ::= V "p$b" ;;
             "p$e" ::= V "p$e") ;;
            "val" ::= BV.add 32 (BV.mul 32 (V "val") 10) (BV.cast 32 (V "ch" - 48)) ;;
            "nd" ::= V "nd" + 1 ;;
            WHEN (V "nd" >? 3 ||? V "val" >? 255) (
              G "ret_parse_quad" ::= 0 ;;
              RET)) (
            "go" ::= 0)) (
          "go" ::= 0)) (
        "go" ::= 0)) ;;
    WHEN (V "nd" ==? 0) (
      G "ret_parse_quad" ::= 0 ;;
      RET) ;;
    ("$v" ::= V "val" ;;
     "$a" ::= V "out" + V "i" ;;
     ASSERT (V "out$b" <=? V "out" + V "i" &&? V "out" + V "i" + 1 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    WHEN (V "i" <? 3) (
      WHEN (V "stop" <=? V "p") (
        G "ret_parse_quad" ::= 0 ;;
        RET) ;;
      (("$a" ::= V "p" + 0 ;;
        ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
        "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
      ("p" ::= V "p" + 1 ;;
       "p$b" ::= V "p$b" ;;
       "p$e" ::= V "p$e") ;;
      WHEN (V "ch" !=? 46) (
        G "ret_parse_quad" ::= 0 ;;
        RET)) ;;
    "i" ::= V "i" + 1) ;;
  IF (V "p" ==? V "stop") (
    G "ret_parse_quad" ::= 1 ;;
    RET) (
    G "ret_parse_quad" ::= 0 ;;
    RET)

def parse_groupsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [16] ;;
   ("tmp" ::= G "ret_alloca" + 0 ;;
    "tmp$b" ::= G "ret_alloca$b" ;;
    "tmp$e" ::= G "ret_alloca$e") ;;
   CALL "memset" [V "tmp" + 0, V "tmp$b", V "tmp$e", 0, 16] ;;
   ("tp" ::= V "tmp" + 0 ;;
    "tp$b" ::= V "tmp$b" ;;
    "tp$e" ::= V "tmp$e") ;;
   ("tend" ::= V "tmp" + 16 ;;
    "tend$b" ::= V "tmp$b" ;;
    "tend$e" ::= V "tmp$e") ;;
   ("gap" ::= 0 ;;
    "gap$b" ::= 0 ;;
    "gap$e" ::= 0) ;;
   ("p" ::= V "src" + 0 ;;
    "p$b" ::= V "src$b" ;;
    "p$e" ::= V "src$e") ;;
   ("tok" ::= V "src" + 0 ;;
    "tok$b" ::= V "src$b" ;;
    "tok$e" ::= V "src$e") ;;
   "val" ::= 0 ;;
   "saw" ::= 0 ;;
   "nx" ::= 0 ;;
   WHEN (V "src" ==? 0 ||? V "stop" ==? 0 ||? V "out" ==? 0 ||? V "stop" <=? V "src") (
     G "ret_parse_groups" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("$a" ::= V "p" + 0 ;;
     ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
     "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
   WHEN (V "ch" ==? 58) (
     ("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     WHEN (V "stop" <=? V "p") (
       G "ret_parse_groups" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     (("$a" ::= V "p" + 0 ;;
       ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
       "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
     WHEN (V "ch" !=? 58) (
       G "ret_parse_groups" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("gap" ::= V "tp" + 0 ;;
      "gap$b" ::= V "tp$b" ;;
      "gap$e" ::= V "tp$e") ;;
     ("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     "tok" ::= V "p" + 0 ;;
     "tok$b" ::= V "p$b" ;;
     "tok$e" ::= V "p$e") ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1 &&? V "p" <? V "stop") (
     (("$a" ::= V "p" + 0 ;;
       ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
       "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
     IF (V "ch" ==? 58) (
       IF (V "saw" ==? 0) (
         WHEN (V "gap" !=? 0) (
           G "ret_parse_groups" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         ("gap" ::= V "tp" + 0 ;;
          "gap$b" ::= V "tp$b" ;;
          "gap$e" ::= V "tp$e") ;;
         ("p" ::= V "p" + 1 ;;
          "p$b" ::= V "p$b" ;;
          "p$e" ::= V "p$e") ;;
         "tok" ::= V "p" + 0 ;;
         "tok$b" ::= V "p$b" ;;
         "tok$e" ::= V "p$e") (
         WHEN (V "tend" <? V "tp" + 2) (
           G "ret_parse_groups" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         (("$v" ::= BV.lshr 32 (V "val") 8 ;;
           "$a" ::= V "tp" + 0 ;;
           ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 1 <=? V "tp$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          ("tp" ::= V "tp" + 1 ;;
           "tp$b" ::= V "tp$b" ;;
           "tp$e" ::= V "tp$e") ;;
          ("$v" ::= BV.band 32 (V "val") 255 ;;
           "$a" ::= V "tp" + 0 ;;
           ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 1 <=? V "tp$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           SKIP) ;;
          "tp" ::= V "tp" + 1 ;;
          "tp$b" ::= V "tp$b" ;;
          "tp$e" ::= V "tp$e") ;;
         "val" ::= 0 ;;
         "saw" ::= 0 ;;
         "nx" ::= 0 ;;
         ("p" ::= V "p" + 1 ;;
          "p$b" ::= V "p$b" ;;
          "p$e" ::= V "p$e") ;;
         ("tok" ::= V "p" + 0 ;;
          "tok$b" ::= V "p$b" ;;
          "tok$e" ::= V "p$e") ;;
         WHEN (V "stop" <=? V "p") (
           G "ret_parse_groups" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET))) (
       IF (V "ch" ==? 46) (
         WHEN (V "tend" <? V "tp" + 4) (
           G "ret_parse_groups" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         CALL "parse_quad" [V "tok" + 0, V "tok$b", V "tok$e", V "stop" + 0, V "stop$b", V "stop$e", V "tp" + 0, V "tp$b", V "tp$e"] ;;
         WHEN (G "ret_parse_quad" ==? 0) (
           G "ret_parse_groups" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         ("tp" ::= V "tp" + 4 ;;
          "tp$b" ::= V "tp$b" ;;
          "tp$e" ::= V "tp$e") ;;
         "saw" ::= 0 ;;
         "go" ::= 0) (
         CALL "digit_val" [V "ch"] ;;
         "hv" ::= G "ret_digit_val" ;;
         WHEN (V "hv" <? 0 ||? V "nx" >=? 4) (
           G "ret_parse_groups" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET) ;;
         "val" ::= BV.bor 32 (BV.shl 32 (V "val") 4) (BV.cast 32 (V "hv")) ;;
         "saw" ::= 1 ;;
         "nx" ::= V "nx" + 1 ;;
         "p" ::= V "p" + 1 ;;
         "p$b" ::= V "p$b" ;;
         "p$e" ::= V "p$e"))) ;;
   WHEN (V "saw" !=? 0) (
     WHEN (V "tend" <? V "tp" + 2) (
       G "ret_parse_groups" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$v" ::= BV.lshr 32 (V "val") 8 ;;
      "$a" ::= V "tp" + 0 ;;
      ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 1 <=? V "tp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     ("tp" ::= V "tp" + 1 ;;
      "tp$b" ::= V "tp$b" ;;
      "tp$e" ::= V "tp$e") ;;
     ("$v" ::= BV.band 32 (V "val") 255 ;;
      "$a" ::= V "tp" + 0 ;;
      ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 1 <=? V "tp$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "tp" ::= V "tp" + 1 ;;
     "tp$b" ::= V "tp$b" ;;
     "tp$e" ::= V "tp$e") ;;
   WHEN (V "gap" !=? 0) (
     "k" ::= V "tp" - V "gap" ;;
     WHEN (V "tp" ==? V "tend") (
       G "ret_parse_groups" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     CALL "memmove" [V "tend" + -V "k", V "tend$b", V "tend$e", V "gap" + 0, V "gap$b", V "gap$e", V "k"] ;;
     CALL "memset" [V "gap" + 0, V "gap$b", V "gap$e", 0, V "tend" - V "k" - V "gap"] ;;
     "tp" ::= V "tend" + 0 ;;
     "tp$b" ::= V "tend$b" ;;
     "tp$e" ::= V "tend$e") ;;
   WHEN (V "tp" !=? V "tend") (
     G "ret_parse_groups" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "memcpy" [V "out" + 0, V "out$b", V "out$e", V "tmp" + 0, V "tmp$b", V "tmp$e", 16] ;;
   G "ret_parse_groups" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def text_to_netBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("quad" ::= G "ret_alloca" + 0 ;;
    "quad$b" ::= G "ret_alloca$b" ;;
    "quad$e" ::= G "ret_alloca$e") ;;
   ("tend" ::= V "txt" + V "len" ;;
    "tend$b" ::= V "txt$b" ;;
    "tend$e" ::= V "txt$e") ;;
   ("e" ::= V "txt" + 0 ;;
    "e$b" ::= V "txt$b" ;;
    "e$e" ::= V "txt$e") ;;
   ("scope" ::= 0 ;;
    "scope$b" ::= 0 ;;
    "scope$e" ::= 0) ;;
   "ok" ::= 1 ;;
   WHILE (V "ok" ==? 1) (
     IF (V "e" <? V "tend") (
       (("$a" ::= V "e" + 0 ;;
         ASSERT (V "e$b" <=? V "e" + 0 &&? V "e" + 0 + 1 <=? V "e$e") ;;
         "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
        WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
       IF (V "ch" !=? 0) (
         "e" ::= V "e" + 1 ;;
         "e$b" ::= V "e$b" ;;
         "e$e" ::= V "e$e") (
         "ok" ::= 0)) (
       "ok" ::= 0)) ;;
   CALL "memchr" [V "txt" + 0, V "txt$b", V "txt$e", 37, V "e" - V "txt"] ;;
   ("scope" ::= G "ret_memchr" + 0 ;;
    "scope$b" ::= G "ret_memchr$b" ;;
    "scope$e" ::= G "ret_memchr$e") ;;
   WHEN (V "scope" !=? 0) (
     ("z" ::= V "scope" + 1 ;;
      "z$b" ::= V "scope$b" ;;
      "z$e" ::= V "scope$e") ;;
     WHILE (V "z" <? V "e") (
       "ok" ::= 0 ;;
       WHEN (V "ok" ==? 0) (
         (("$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
         WHEN (V "ch" >=? 48) (
           (("$a" ::= V "z" + 0 ;;
             ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
             "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
           WHEN (V "ch" <=? 57) ("ok" ::= 1))) ;;
       WHEN (V "ok" ==? 0) (
         (("$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
         WHEN (V "ch" >=? 97) (
           (("$a" ::= V "z" + 0 ;;
             ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
             "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
           WHEN (V "ch" <=? 122) ("ok" ::= 1))) ;;
       WHEN (V "ok" ==? 0) (
         (("$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
         WHEN (V "ch" >=? 65) (
           (("$a" ::= V "z" + 0 ;;
             ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
             "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
            WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
           WHEN (V "ch" <=? 90) ("ok" ::= 1))) ;;
       WHEN (V "ok" ==? 0) (
         (("$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
         WHEN (V "ch" ==? 45) ("ok" ::= 1)) ;;
       WHEN (V "ok" ==? 0) (
         (("$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
         WHEN (V "ch" ==? 95) ("ok" ::= 1)) ;;
       WHEN (V "ok" ==? 0) (
         (("$a" ::= V "z" + 0 ;;
           ASSERT (V "z$b" <=? V "z" + 0 &&? V "z" + 0 + 1 <=? V "z$e") ;;
           "ch" ::= A "mem" (V "$a") + 256 * 0) ;;
          WHEN (V "ch" >=? 128) ("ch" ::= V "ch" - 256)) ;;
         WHEN (V "ch" ==? 46) ("ok" ::= 1)) ;;
       WHEN (V "ok" ==? 0) (
         G "ret_text_to_net" ::= -1 ;;
         G "stk_top" ::= V "$sp" ;;
         RET) ;;
       "z" ::= V "z" + 1 ;;
       "z$b" ::= V "z$b" ;;
       "z$e" ::= V "z$e") ;;
     WHEN (V "e" <=? V "scope" + 1) (
       G "ret_text_to_net" ::= -1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "e" ::= V "scope" + 0 ;;
     "e$b" ::= V "scope$b" ;;
     "e$e" ::= V "scope$e") ;;
   CALL "memchr" [V "txt" + 0, V "txt$b", V "txt$e", 58, V "e" - V "txt"] ;;
   IF (G "ret_memchr" !=? 0) ("six" ::= 1) ("six" ::= 0) ;;
   WHEN (V "scope" !=? 0 &&? V "six" ==? 0) (
     G "ret_text_to_net" ::= -1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "six" !=? 0) (
     CALL "parse_groups" [V "txt" + 0, V "txt$b", V "txt$e", V "e" + 0, V "e$b", V "e$e", V "out" + 0, V "out$b", V "out$e"] ;;
     IF (G "ret_parse_groups" !=? 0) (
       G "ret_text_to_net" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       G "ret_text_to_net" ::= -1 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   CALL "parse_quad" [V "txt" + 0, V "txt$b", V "txt$e", V "e" + 0, V "e$b", V "e$e", V "quad" + 0, V "quad$b", V "quad$e"] ;;
   WHEN (G "ret_parse_quad" ==? 0) (
     G "ret_text_to_net" ::= -1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "memset" [V "out" + 0, V "out$b", V "out$e", 0, 10] ;;
   ("$v" ::= 255 ;;
    "$a" ::= V "out" + 10 ;;
    ASSERT (V "out$b" <=? V "out" + 10 &&? V "out" + 10 + 1 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 255 ;;
    "$a" ::= V "out" + 11 ;;
    ASSERT (V "out$b" <=? V "out" + 11 &&? V "out" + 11 + 1 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   CALL "memcpy" [V "out" + 12, V "out$b", V "out$e", V "quad" + 0, V "quad$b", V "quad$e", 4] ;;
   G "ret_text_to_net" ::= 0 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- Text to a 16-byte network address: four dotted decimal numbers (stored after
ten zero bytes and two `0xFF` bytes), or eight colon-separated groups of up to
four base-16 digits, where one `::` stands for a run of zero groups and the
last two groups may be written as four dotted decimal numbers, optionally
followed by `%` and a scope name. The text ends at `len` bytes or at a NUL.
The harness converts the whole input into a 16-byte heap buffer. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_digit_val" : GVar), ("ret_parse_quad" : GVar), ("ret_parse_groups" : GVar), ("ret_text_to_net" : GVar), ("h_r" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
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
    (("digit_val", proc ["ch"] ["u", "$a", "$v"] digit_valBody) : PName × Proc),
    (("parse_quad", proc ["src", "src$b", "src$e", "stop", "stop$b", "stop$e", "out", "out$b", "out$e"] ["i", "val", "nd", "ch", "go", "p", "p$b", "p$e", "$a", "$v"] parse_quadBody) : PName × Proc),
    (("parse_groups", proc ["src", "src$b", "src$e", "stop", "stop$b", "stop$e", "out", "out$b", "out$e"] [("val" : Var), ("saw" : Var), ("nx" : Var), ("ch" : Var), ("hv" : Var), ("go" : Var), ("k" : Var), ("tmp" : Var), ("tmp$b" : Var), ("tmp$e" : Var), ("tp" : Var), ("tp$b" : Var), ("tp$e" : Var), ("tend" : Var), ("tend$b" : Var), ("tend$e" : Var), ("gap" : Var), ("gap$b" : Var), ("gap$e" : Var), ("p" : Var), ("p$b" : Var), ("p$e" : Var), ("tok" : Var), ("tok$b" : Var), ("tok$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] parse_groupsBody) : PName × Proc),
    (("text_to_net", proc ["out", "out$b", "out$e", "txt", "txt$b", "txt$e", "len"] [("ch" : Var), ("ok" : Var), ("six" : Var), ("tend" : Var), ("tend$b" : Var), ("tend$e" : Var), ("e" : Var), ("e$b" : Var), ("e$e" : Var), ("scope" : Var), ("scope$b" : Var), ("scope$e" : Var), ("z" : Var), ("z$b" : Var), ("z$e" : Var), ("quad" : Var), ("quad$b" : Var), ("quad$e" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] text_to_netBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T481
