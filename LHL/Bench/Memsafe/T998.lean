/-
  memsafe benchmark `memsafe_998`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T998Wf.lean`.

  SPDX-License-Identifier: Apache-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T998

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
   IF (G "$n" ==? 0) (
     G "h_stage" ::= 0) (
     G "h_stage" ::= 1 ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "md" ::= A "mem" (V "$a") + 256 * 0) ;;
     "sm" ::= V "md" % 4 ;;
     ("$a" ::= G "$in" + 0 ;;
      ASSERT (G "$in$b" <=? G "$in" + 0 &&? G "$in" + 0 + 1 <=? G "$in$e") ;;
      "md" ::= A "mem" (V "$a") + 256 * 0) ;;
     "dm" ::= V "md" / 4 % 4 ;;
     (CALL "malloc" [16] ;;
      G "h_c" ::= G "ret_malloc" + 0 ;;
      G "h_c$b" ::= G "ret_malloc$b" ;;
      G "h_c$e" ::= G "ret_malloc$e") ;;
     (G "h_p" ::= G "$in" + 1 ;;
      G "h_p$b" ::= G "$in$b" ;;
      G "h_p$e" ::= G "$in$e") ;;
     (("$v" ::= G "h_p" ;;
       "$a" ::= G "h_c" + 0 ;;
       ASSERT (G "h_c$b" <=? G "h_c" + 0 &&? G "h_c" + 0 + 8 <=? G "h_c$e") ;;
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
      "$a" ::= G "h_c" + 8 ;;
      ASSERT (G "h_c$b" <=? G "h_c" + 8 &&? G "h_c" + 8 + 8 <=? G "h_c$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
      "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
      "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
      "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
      SKIP) ;;
     (CALL "malloc" [48] ;;
      G "h_b" ::= G "ret_malloc" + 0 ;;
      G "h_b$b" ::= G "ret_malloc$b" ;;
      G "h_b$e" ::= G "ret_malloc$e") ;;
     CALL "open_grow" [G "h_b" + 0, G "h_b$b", G "h_b$e", 0] ;;
     (CALL "alloca" [4] ;;
      G "h_up" ::= G "ret_alloca" + 0 ;;
      G "h_up$b" ::= G "ret_alloca$b" ;;
      G "h_up$e" ::= G "ret_alloca$e") ;;
     G "h_k" ::= 0 ;;
     G "h_st" ::= 1 ;;
     G "h_sum" ::= 0 ;;
     "go" ::= 1 ;;
     ("$a" ::= G "h_c" + 8 ;;
      ASSERT (G "h_c$b" <=? G "h_c" + 8 &&? G "h_c" + 8 + 8 <=? G "h_c$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHILE (V "go" ==? 1 &&? V "l" >? 0 &&? G "h_k" <? 64) (
       IF (V "sm" ==? 0) (
         CALL "get_var" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_up" + 0, G "h_up$b", G "h_up$e"] ;;
         "r" ::= G "ret_get_var") (
         IF (V "sm" ==? 1) (
           CALL "get_byte" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_up" + 0, G "h_up$b", G "h_up$e"] ;;
           "r" ::= G "ret_get_byte") (
           IF (V "sm" ==? 2) (
             CALL "get_two" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_up" + 0, G "h_up$b", G "h_up$e"] ;;
             "r" ::= G "ret_get_two") (
             CALL "get_four" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_up" + 0, G "h_up$b", G "h_up$e"] ;;
             "r" ::= G "ret_get_four"))) ;;
       IF (V "r" ==? 0) (
         G "h_st" ::= 0 ;;
         "go" ::= 0) (
         ("$a" ::= G "h_up" + 0 ;;
          ASSERT (G "h_up$b" <=? G "h_up" + 0 &&? G "h_up" + 0 + 4 <=? G "h_up$e") ;;
          "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         CALL "var_len" [V "u"] ;;
         G "h_sum" ::= G "h_sum" + G "ret_var_len" ;;
         ("$a" ::= G "h_up" + 0 ;;
          ASSERT (G "h_up$b" <=? G "h_up" + 0 &&? G "h_up" + 0 + 4 <=? G "h_up$e") ;;
          "u" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         IF (V "dm" ==? 0) (
           CALL "add_var" [G "h_b" + 0, G "h_b$b", G "h_b$e", V "u"] ;;
           "r" ::= G "ret_add_var") (
           IF (V "dm" ==? 1) (
             CALL "add_byte" [G "h_b" + 0, G "h_b$b", G "h_b$e", V "u"] ;;
             "r" ::= G "ret_add_byte") (
             IF (V "dm" ==? 2) (
               CALL "add_two" [G "h_b" + 0, G "h_b$b", G "h_b$e", V "u"] ;;
               "r" ::= G "ret_add_two") (
               CALL "add_four" [G "h_b" + 0, G "h_b$b", G "h_b$e", V "u"] ;;
               "r" ::= G "ret_add_four"))) ;;
         IF (V "r" ==? 0) (
           G "h_st" ::= 2 ;;
           "go" ::= 0) (
           G "h_k" ::= G "h_k" + 1 ;;
           "$a" ::= G "h_c" + 8 ;;
           ASSERT (G "h_c$b" <=? G "h_c" + 8 &&? G "h_c" + 8 + 8 <=? G "h_c$e") ;;
           "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))))) ;;
     (CALL "alloca" [8] ;;
      G "h_obuf" ::= G "ret_alloca" + 0 ;;
      G "h_obuf$b" ::= G "ret_alloca$b" ;;
      G "h_obuf$e" ::= G "ret_alloca$e") ;;
     (CALL "alloca" [8] ;;
      G "h_lenp" ::= G "ret_alloca" + 0 ;;
      G "h_lenp$b" ::= G "ret_alloca$b" ;;
      G "h_lenp$e" ::= G "ret_alloca$e") ;;
     CALL "finish_b" [G "h_b" + 0, G "h_b$b", G "h_b$e", G "h_obuf" + 0, G "h_obuf$b", G "h_obuf$e", G "h_lenp" + 0, G "h_lenp$b", G "h_lenp$e"] ;;
     G "h_f" ::= G "ret_finish_b")) ;;
  G "stk_top" ::= V "$sp"

def open_growBody : Cmd :=
  CALL "zero_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  CALL "malloc" [V "cap"] ;;
  ("buf" ::= G "ret_malloc" + 0 ;;
   "buf$b" ::= G "ret_malloc$b" ;;
   "buf$e" ::= G "ret_malloc$e") ;;
  WHEN (V "cap" >? 0 &&? V "buf" ==? 0) (
    G "ret_open_grow" ::= 0 ;;
    RET) ;;
  CALL "start_b" [V "b" + 0, V "b$b", V "b$e", V "buf" + 0, V "buf$b", V "buf$e", V "cap", 1] ;;
  G "ret_open_grow" ::= 1 ;;
  RET

def get_varBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [1] ;;
    "cp" ::= G "ret_alloca" + 0 ;;
    "cp$b" ::= G "ret_alloca$b" ;;
    "cp$e" ::= G "ret_alloca$e") ;;
   CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "cp" + 0, V "cp$b", V "cp$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_get_var" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "cp" + 0 ;;
    ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "c" <=? 127) (
     ("$a" ::= V "cp" + 0 ;;
      ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= V "c" ;;
      "$a" ::= V "out" + 0 ;;
      ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     G "ret_get_var" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "cp" + 0 ;;
    ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (BV.band 8 (V "c") 224 ==? 192) (
     ("$a" ::= V "cp" + 0 ;;
      ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     "v" ::= BV.band 32 (V "c") 31 ;;
     "len" ::= 1 ;;
     "lb" ::= 128) (
     ("$a" ::= V "cp" + 0 ;;
      ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (BV.band 8 (V "c") 240 ==? 224) (
       ("$a" ::= V "cp" + 0 ;;
        ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       "v" ::= BV.band 32 (V "c") 15 ;;
       "len" ::= 2 ;;
       "lb" ::= 2048) (
       ("$a" ::= V "cp" + 0 ;;
        ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (BV.band 8 (V "c") 248 ==? 240) (
         ("$a" ::= V "cp" + 0 ;;
          ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * 0) ;;
         "v" ::= BV.band 32 (V "c") 7 ;;
         "len" ::= 3 ;;
         "lb" ::= 65536) (
         G "ret_get_var" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET))) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "len") (
     CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "cp" + 0, V "cp$b", V "cp$e"] ;;
     WHEN (G "ret_take_u8" ==? 0) (
       G "ret_get_var" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "cp" + 0 ;;
      ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (BV.band 8 (V "c") 192 !=? 128) (
       G "ret_get_var" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "v" ::= BV.shl 32 (V "v") 6 ;;
     ("$a" ::= V "cp" + 0 ;;
      ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     "v" ::= BV.bor 32 (V "v") (BV.band 32 (V "c") 63) ;;
     "i" ::= BV.add 64 (V "i") 1) ;;
   CALL "valid_cp" [V "v"] ;;
   WHEN (G "ret_valid_cp" ==? 0 ||? V "v" <? V "lb") (
     G "ret_get_var" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= V "v" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_get_var" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_byteBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [1] ;;
    "cp" ::= G "ret_alloca" + 0 ;;
    "cp$b" ::= G "ret_alloca$b" ;;
    "cp$e" ::= G "ret_alloca$e") ;;
   CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "cp" + 0, V "cp$b", V "cp$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_get_byte" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "cp" + 0 ;;
    ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 1 <=? V "cp$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * 0) ;;
   ("$v" ::= V "c" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_get_byte" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_twoBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [2] ;;
    "cp" ::= G "ret_alloca" + 0 ;;
    "cp$b" ::= G "ret_alloca$b" ;;
    "cp$e" ::= G "ret_alloca$e") ;;
   CALL "take_u16" [V "s" + 0, V "s$b", V "s$e", V "cp" + 0, V "cp$b", V "cp$e"] ;;
   WHEN (G "ret_take_u16" ==? 0) (
     G "ret_get_two" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "cp" + 0 ;;
    ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 2 <=? V "cp$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   CALL "valid_cp" [V "c"] ;;
   WHEN (G "ret_valid_cp" ==? 0) (
     G "ret_get_two" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "cp" + 0 ;;
    ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 2 <=? V "cp$e") ;;
    "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   ("$v" ::= V "c" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_get_two" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_fourBody : Cmd :=
  CALL "take_u32" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e"] ;;
  WHEN (G "ret_take_u32" ==? 0) (
    G "ret_get_four" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "out" + 0 ;;
   ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  CALL "valid_cp" [V "c"] ;;
  G "ret_get_four" ::= G "ret_valid_cp" ;;
  RET

def var_lenBody : Cmd :=
  WHEN (V "u" <=? 127) (
    G "ret_var_len" ::= 1 ;;
    RET) ;;
  WHEN (V "u" <=? 2047) (
    G "ret_var_len" ::= 2 ;;
    RET) ;;
  WHEN (V "u" <=? 65535) (
    G "ret_var_len" ::= 3 ;;
    RET) ;;
  G "ret_var_len" ::= 4 ;;
  RET

def add_varBody : Cmd :=
  CALL "valid_cp" [V "u"] ;;
  WHEN (G "ret_valid_cp" ==? 0) (
    G "ret_add_var" ::= 0 ;;
    RET) ;;
  WHEN (V "u" <=? 127) (
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.cast 8 (V "u")] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    G "ret_add_var" ::= 1 ;;
    RET) ;;
  WHEN (V "u" <=? 2047) (
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 192 (BV.lshr 32 (V "u") 6)] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 128 (BV.band 32 (V "u") 63)] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    G "ret_add_var" ::= 1 ;;
    RET) ;;
  WHEN (V "u" <=? 65535) (
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 224 (BV.lshr 32 (V "u") 12)] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 128 (BV.band 32 (BV.lshr 32 (V "u") 6) 63)] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 128 (BV.band 32 (V "u") 63)] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    G "ret_add_var" ::= 1 ;;
    RET) ;;
  WHEN (V "u" <=? 1114111) (
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 240 (BV.lshr 32 (V "u") 18)] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 128 (BV.band 32 (BV.lshr 32 (V "u") 12) 63)] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 128 (BV.band 32 (BV.lshr 32 (V "u") 6) 63)] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.bor 32 128 (BV.band 32 (V "u") 63)] ;;
    WHEN (G "ret_add_u8" ==? 0) (
      G "ret_add_var" ::= 0 ;;
      RET) ;;
    G "ret_add_var" ::= 1 ;;
    RET) ;;
  G "ret_add_var" ::= 0 ;;
  RET

def add_byteBody : Cmd :=
  WHEN (V "u" >? 255) (
    G "ret_add_byte" ::= 0 ;;
    RET) ;;
  CALL "add_u8" [V "b" + 0, V "b$b", V "b$e", BV.cast 8 (V "u")] ;;
  G "ret_add_byte" ::= G "ret_add_u8" ;;
  RET

def add_twoBody : Cmd :=
  WHEN (V "u" >? 65535) (
    G "ret_add_two" ::= 0 ;;
    RET) ;;
  CALL "valid_cp" [V "u"] ;;
  WHEN (G "ret_valid_cp" ==? 0) (
    G "ret_add_two" ::= 0 ;;
    RET) ;;
  CALL "add_u16" [V "b" + 0, V "b$b", V "b$e", BV.cast 16 (V "u")] ;;
  G "ret_add_two" ::= G "ret_add_u16" ;;
  RET

def add_fourBody : Cmd :=
  CALL "valid_cp" [V "u"] ;;
  WHEN (G "ret_valid_cp" ==? 0) (
    G "ret_add_four" ::= 0 ;;
    RET) ;;
  CALL "add_u32" [V "b" + 0, V "b$b", V "b$e", V "u"] ;;
  G "ret_add_four" ::= G "ret_add_u32" ;;
  RET

def finish_bBody : Cmd :=
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" !=? 0) (
    G "ret_finish_b" ::= 0 ;;
    RET) ;;
  CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  WHEN (G "ret_flush_b" ==? 0) (
    G "ret_finish_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "x") 1 !=? 0 &&? (V "od" ==? 0 ||? V "ol" ==? 0)) (
    G "ret_finish_b" ::= 0 ;;
    RET) ;;
  WHEN (V "od" !=? 0) (
    ("$a" ::= V "b" + (16 + 0) ;;
     ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    "$v" ::= V "buf" ;;
    "$a" ::= V "od" + 0 ;;
    ASSERT (V "od$b" <=? V "od" + 0 &&? V "od" + 0 + 8 <=? V "od$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "buf$b" ;;
    "mend"⟦V "$a"⟧ ::= V "buf$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
  WHEN (V "ol" !=? 0) (
    ("$a" ::= V "b" + (16 + 8) ;;
     ASSERT (V "b$b" <=? V "b" + (16 + 8) &&? V "b" + (16 + 8) + 8 <=? V "b$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "$v" ::= V "l" ;;
    "$a" ::= V "ol" + 0 ;;
    ASSERT (V "ol$b" <=? V "ol" + 0 &&? V "ol" + 0 + 8 <=? V "ol$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  ("$v" ::= V "z" ;;
   "$a" ::= V "b" + (16 + 0) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
   "mend"⟦V "$a"⟧ ::= V "z$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  CALL "drop_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  G "ret_finish_b" ::= 1 ;;
  RET

def zero_bBody : Cmd :=
  WHEN (48 !=? 0) (CALL "memset" [V "b" + 0, V "b$b", V "b$e", 0, 48])

def start_bBody : Cmd :=
  ("$v" ::= 0 ;;
   "$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  ("$v" ::= V "z" ;;
   "$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
   "mend"⟦V "$a"⟧ ::= V "z$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "buf" ;;
   "$a" ::= V "b" + (16 + 0) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "buf$b" ;;
   "mend"⟦V "$a"⟧ ::= V "buf$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "b" + (16 + 8) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 8) &&? V "b" + (16 + 8) + 8 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$v" ::= V "cap" ;;
   "$a" ::= V "b" + (16 + 16) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 16) &&? V "b" + (16 + 16) + 8 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  ("$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= BV.bor 8 (BV.band 8 (V "x") 254) (BV.band 8 (V "grow") 1) ;;
   "$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  "$v" ::= BV.band 8 (V "x") 253 ;;
  "$a" ::= V "b" + (16 + 24) ;;
  ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  SKIP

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

def valid_cpBody : Cmd :=
  IF (!? (V "v" >? 1114111 ||? BV.band 32 (V "v") 65534 ==? 65534 ||? V "v" >=? 64976 &&? V "v" <=? 65007 ||? V "v" >=? 55296 &&? V "v" <=? 57343)) (
    G "ret_valid_cp" ::= 1 ;;
    RET) (
    G "ret_valid_cp" ::= 0 ;;
    RET)

def take_u16Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "vp" ::= G "ret_alloca" + 0 ;;
    "vp$b" ::= G "ret_alloca$b" ;;
    "vp$e" ::= G "ret_alloca$e") ;;
   CALL "take_be" [V "s" + 0, V "s$b", V "s$e", V "vp" + 0, V "vp$b", V "vp$e", 2] ;;
   WHEN (G "ret_take_be" ==? 0) (
     G "ret_take_u16" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "vp" + 0 ;;
    ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$v" ::= V "v" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 2 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   G "ret_take_u16" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def take_u32Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "vp" ::= G "ret_alloca" + 0 ;;
    "vp$b" ::= G "ret_alloca$b" ;;
    "vp$e" ::= G "ret_alloca$e") ;;
   CALL "take_be" [V "s" + 0, V "s$b", V "s$e", V "vp" + 0, V "vp$b", V "vp$e", 4] ;;
   WHEN (G "ret_take_be" ==? 0) (
     G "ret_take_u32" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "vp" + 0 ;;
    ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
    "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$v" ::= V "v" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_take_u32" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_u8Body : Cmd :=
  CALL "add_u" [V "b" + 0, V "b$b", V "b$e", BV.cast 8 (V "v"), 1] ;;
  G "ret_add_u8" ::= G "ret_add_u" ;;
  RET

def add_u16Body : Cmd :=
  CALL "add_u" [V "b" + 0, V "b$b", V "b$e", BV.cast 16 (V "v"), 2] ;;
  G "ret_add_u16" ::= G "ret_add_u" ;;
  RET

def add_u32Body : Cmd :=
  CALL "add_u" [V "b" + 0, V "b$b", V "b$e", BV.cast 32 (V "v"), 4] ;;
  G "ret_add_u32" ::= G "ret_add_u" ;;
  RET

def flush_bBody : Cmd :=
  CALL "base_of" [V "b" + 0, V "b$b", V "b$e"] ;;
  ("s" ::= G "ret_base_of" + 0 ;;
   "s$b" ::= G "ret_base_of$b" ;;
   "s$e" ::= G "ret_base_of$e") ;;
  WHEN (V "s" ==? 0) (
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 24 ;;
   ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "x") 2 !=? 0) (
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "c" ::= A "mem" (V "$a") ;;
   "c$b" ::= A "mbase" (V "$a") ;;
   "c$e" ::= A "mend" (V "$a")) ;;
  WHEN (V "c" ==? 0) (
    G "ret_flush_b" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "c" ::= A "mem" (V "$a") ;;
   "c$b" ::= A "mbase" (V "$a") ;;
   "c$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "c" + 8 ;;
   ASSERT (V "c$b" <=? V "c" + 8 &&? V "c" + 8 + 1 <=? V "c$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ASSERT (V "x" !=? 0) ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "k" ::= A "mem" (V "$a") ;;
   "k$b" ::= A "mbase" (V "$a") ;;
   "k$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "k" + 16 ;;
   ASSERT (V "k$b" <=? V "k" + 16 &&? V "k" + 16 + 8 <=? V "k$e") ;;
   "kb" ::= A "mem" (V "$a") ;;
   "kb$b" ::= A "mbase" (V "$a") ;;
   "kb$e" ::= A "mend" (V "$a")) ;;
  ASSERT (V "kb" ==? V "s") ;;
  ("$a" ::= V "k" + 24 ;;
   ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$a" ::= V "k" + 32 ;;
   ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
   "p" ::= A "mem" (V "$a") + 256 * 0) ;;
  "start" ::= BV.add 64 (V "o") (V "p") ;;
  ("$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "c" ::= A "mem" (V "$a") ;;
   "c$b" ::= A "mbase" (V "$a") ;;
   "c$e" ::= A "mend" (V "$a")) ;;
  CALL "flush_b" [V "c" + 0, V "c$b", V "c$e"] ;;
  WHEN (G "ret_flush_b" ==? 0) (
    CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "k" + 24 ;;
   ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
   "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "x" ::= 0 ;;
  IF (V "start" <? V "o") (
    "x" ::= 1) (
    ("$a" ::= V "s" + 8 ;;
     ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "l" <? V "start") ("x" ::= 1)) ;;
  WHEN (V "x" ==? 1) (
    CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "len" ::= BV.sub 64 (V "l") (V "start") ;;
  ("$a" ::= V "k" + 33 ;;
   ASSERT (V "k$b" <=? V "k" + 33 &&? V "k" + 33 + 1 <=? V "k$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "x") 1 !=? 0) (
    ("$a" ::= V "k" + 32 ;;
     ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
     "p" ::= A "mem" (V "$a") + 256 * 0) ;;
    ASSERT (V "p" ==? 1) ;;
    WHEN (V "len" >? 4294967294) (
      CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
      G "ret_flush_b" ::= 0 ;;
      RET) ;;
    IF (V "len" >? 16777215) (
      "ll" ::= 5 ;;
      "ilb" ::= 132) (
      IF (V "len" >? 65535) (
        "ll" ::= 4 ;;
        "ilb" ::= 131) (
        IF (V "len" >? 255) (
          "ll" ::= 3 ;;
          "ilb" ::= 130) (
          IF (V "len" >? 127) (
            "ll" ::= 2 ;;
            "ilb" ::= 129) (
            "ll" ::= 1 ;;
            "ilb" ::= BV.cast 8 (V "len") ;;
            "len" ::= 0)))) ;;
    WHEN (V "ll" !=? 1) (
      "eb" ::= BV.sub 64 (V "ll") 1 ;;
      CALL "add_b" [V "s" + 0, V "s$b", V "s$e", 0, 0, 0, V "eb"] ;;
      WHEN (G "ret_add_b" ==? 0) (
        CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
        G "ret_flush_b" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "s" + 0 ;;
       ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
       "buf" ::= A "mem" (V "$a") ;;
       "buf$b" ::= A "mbase" (V "$a") ;;
       "buf$e" ::= A "mend" (V "$a")) ;;
      WHEN (V "len" !=? 0) (
        CALL "memmove" [V "buf" + BV.add 64 (V "start") (V "eb"), V "buf$b", V "buf$e", V "buf" + V "start", V "buf$b", V "buf$e", V "len"])) ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "k" + 24 ;;
     ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
     "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= BV.add 64 (V "o") 1 ;;
     "$a" ::= V "k" + 24 ;;
     ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    ("$v" ::= V "ilb" ;;
     "$a" ::= V "buf" + V "o" ;;
     ASSERT (V "buf$b" <=? V "buf" + V "o" &&? V "buf" + V "o" + 1 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "$v" ::= BV.sub 8 (V "ll") 1 ;;
    "$a" ::= V "k" + 32 ;;
    ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
  ("$a" ::= V "k" + 32 ;;
   ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
   "p" ::= A "mem" (V "$a") + 256 * 0) ;;
  "i" ::= BV.sub 64 (V "p") 1 ;;
  ("$a" ::= V "k" + 32 ;;
   ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
   "p" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHILE (V "i" <? V "p") (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "k" + 24 ;;
     ASSERT (V "k$b" <=? V "k" + 24 &&? V "k" + 24 + 8 <=? V "k$e") ;;
     "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("$v" ::= BV.cast 8 (V "len") ;;
     "$a" ::= V "buf" + BV.add 64 (V "o") (V "i") ;;
     ASSERT (V "buf$b" <=? V "buf" + BV.add 64 (V "o") (V "i") &&? V "buf" + BV.add 64 (V "o") (V "i") + 1 <=? V "buf$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "len" ::= BV.lshr 64 (V "len") 8 ;;
    "i" ::= BV.sub 64 (V "i") 1 ;;
    "$a" ::= V "k" + 32 ;;
    ASSERT (V "k$b" <=? V "k" + 32 &&? V "k" + 32 + 1 <=? V "k$e") ;;
    "p" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "len" !=? 0) (
    CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
    G "ret_flush_b" ::= 0 ;;
    RET) ;;
  ("kb" ::= 0 ;;
   "kb$b" ::= 0 ;;
   "kb$e" ::= 0) ;;
  ("$v" ::= V "kb" ;;
   "$a" ::= V "k" + 16 ;;
   ASSERT (V "k$b" <=? V "k" + 16 &&? V "k" + 16 + 8 <=? V "k$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "kb$b" ;;
   "mend"⟦V "$a"⟧ ::= V "kb$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= V "kb" ;;
   "$a" ::= V "b" + 0 ;;
   ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "kb$b" ;;
   "mend"⟦V "$a"⟧ ::= V "kb$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  G "ret_flush_b" ::= 1 ;;
  RET

def drop_bBody : Cmd :=
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  ASSERT (V "x" ==? 0) ;;
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" !=? 0) RET ;;
  ("$a" ::= V "b" + (16 + 24) ;;
   ASSERT (V "b$b" <=? V "b" + (16 + 24) &&? V "b" + (16 + 24) + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (BV.band 8 (V "x") 1 !=? 0) (
    ("$a" ::= V "b" + (16 + 0) ;;
     ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    CALL "free" [V "buf" + 0, V "buf$b", V "buf$e"] ;;
    ("z" ::= 0 ;;
     "z$b" ::= 0 ;;
     "z$e" ::= 0) ;;
    "$v" ::= V "z" ;;
    "$a" ::= V "b" + (16 + 0) ;;
    ASSERT (V "b$b" <=? V "b" + (16 + 0) &&? V "b" + (16 + 0) + 8 <=? V "b$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
    "mend"⟦V "$a"⟧ ::= V "z$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP)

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

def take_beBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("r" ::= 0 ;;
   (CALL "alloca" [8] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "take_n" [V "s" + 0, V "s$b", V "s$e", V "pp" + 0, V "pp$b", V "pp$e", V "k"] ;;
   WHEN (G "ret_take_n" ==? 0) (
     G "ret_take_be" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "k") (
     "r" ::= BV.shl 64 (V "r") 8 ;;
     ("$a" ::= V "pp" + 0 ;;
      ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "d" + V "i" ;;
      ASSERT (V "d$b" <=? V "d" + V "i" &&? V "d" + V "i" + 1 <=? V "d$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     "r" ::= BV.bor 64 (V "r") (V "c") ;;
     "i" ::= BV.add 64 (V "i") 1) ;;
   ("$v" ::= V "r" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_take_be" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def add_uBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "op" ::= G "ret_alloca" + 0 ;;
    "op$b" ::= G "ret_alloca$b" ;;
    "op$e" ::= G "ret_alloca$e") ;;
   CALL "add_space" [V "b" + 0, V "b$b", V "b$e", V "op" + 0, V "op$b", V "op$e", V "ll"] ;;
   WHEN (G "ret_add_space" ==? 0) (
     G "ret_add_u" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "i" ::= BV.sub 64 (V "ll") 1 ;;
   WHILE (V "i" <? V "ll") (
     ("$a" ::= V "op" + 0 ;;
      ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 8 <=? V "op$e") ;;
      "o" ::= A "mem" (V "$a") ;;
      "o$b" ::= A "mbase" (V "$a") ;;
      "o$e" ::= A "mend" (V "$a")) ;;
     ("$v" ::= BV.cast 8 (V "v") ;;
      "$a" ::= V "o" + V "i" ;;
      ASSERT (V "o$b" <=? V "o" + V "i" &&? V "o" + V "i" + 1 <=? V "o$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     "v" ::= BV.lshr 64 (V "v") 8 ;;
     "i" ::= BV.sub 64 (V "i") 1) ;;
   WHEN (V "v" !=? 0) (
     CALL "on_err" [V "b" + 0, V "b$b", V "b$e"] ;;
     G "ret_add_u" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   G "ret_add_u" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def base_ofBody : Cmd :=
  ("$a" ::= V "b" + 8 ;;
   ASSERT (V "b$b" <=? V "b" + 8 &&? V "b" + 8 + 1 <=? V "b$e") ;;
   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "x" !=? 0) (
    ("$a" ::= V "b" + 16 ;;
     ASSERT (V "b$b" <=? V "b" + 16 &&? V "b" + 16 + 8 <=? V "b$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    (G "ret_base_of" ::= V "q" + 0 ;;
     G "ret_base_of$b" ::= V "q$b" ;;
     G "ret_base_of$e" ::= V "q$e") ;;
    RET) ;;
  ("q" ::= V "b" + 16 ;;
   "q$b" ::= V "b$b" ;;
   "q$e" ::= V "b$e") ;;
  (G "ret_base_of" ::= V "q" + 0 ;;
   G "ret_base_of$b" ::= V "q$b" ;;
   G "ret_base_of$e" ::= V "q$e") ;;
  RET

def on_errBody : Cmd :=
  CALL "base_of" [V "b" + 0, V "b$b", V "b$e"] ;;
  ("s" ::= G "ret_base_of" + 0 ;;
   "s$b" ::= G "ret_base_of$b" ;;
   "s$e" ::= G "ret_base_of$e") ;;
  (("$a" ::= V "s" + 24 ;;
    ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * 0) ;;
   "$v" ::= BV.bor 8 (V "x") 2 ;;
   "$a" ::= V "s" + 24 ;;
   ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("z" ::= 0 ;;
   "z$b" ::= 0 ;;
   "z$e" ::= 0) ;;
  "$v" ::= V "z" ;;
  "$a" ::= V "b" + 0 ;;
  ASSERT (V "b$b" <=? V "b" + 0 &&? V "b" + 0 + 8 <=? V "b$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "z$b" ;;
  "mend"⟦V "$a"⟧ ::= V "z$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

def add_bBody : Cmd :=
  CALL "reserve_b" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", V "len"] ;;
  WHEN (G "ret_reserve_b" ==? 0) (
    G "ret_add_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.add 64 (V "l") (V "len") ;;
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
  G "ret_add_b" ::= 1 ;;
  RET

def add_spaceBody : Cmd :=
  CALL "flush_b" [V "b" + 0, V "b$b", V "b$e"] ;;
  WHEN (G "ret_flush_b" ==? 0) (
    G "ret_add_space" ::= 0 ;;
    RET) ;;
  CALL "base_of" [V "b" + 0, V "b$b", V "b$e"] ;;
  ("s" ::= G "ret_base_of" + 0 ;;
   "s$b" ::= G "ret_base_of$b" ;;
   "s$e" ::= G "ret_base_of$e") ;;
  CALL "add_b" [V "s" + 0, V "s$b", V "s$e", V "od" + 0, V "od$b", V "od$e", V "len"] ;;
  WHEN (G "ret_add_b" ==? 0) (
    G "ret_add_space" ::= 0 ;;
    RET) ;;
  G "ret_add_space" ::= 1 ;;
  RET

def reserve_bBody : Cmd :=
  WHEN (V "s" ==? 0) (
    G "ret_reserve_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  "nl" ::= BV.add 64 (V "l") (V "len") ;;
  ("$a" ::= V "s" + 8 ;;
   ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
   "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "nl" <? V "l") (
    (("$a" ::= V "s" + 24 ;;
      ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= BV.bor 8 (V "x") 2 ;;
     "$a" ::= V "s" + 24 ;;
     ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    G "ret_reserve_b" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "s" + 16 ;;
   ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 8 <=? V "s$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "c" <? V "nl") (
    ("$a" ::= V "s" + 24 ;;
     ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (BV.band 8 (V "x") 1 ==? 0) (
      (("$a" ::= V "s" + 24 ;;
        ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "$v" ::= BV.bor 8 (V "x") 2 ;;
       "$a" ::= V "s" + 24 ;;
       ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_reserve_b" ::= 0 ;;
      RET) ;;
    ("$a" ::= V "s" + 16 ;;
     ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 8 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "nc" ::= BV.mul 64 (V "c") 2 ;;
    ("$a" ::= V "s" + 16 ;;
     ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 8 <=? V "s$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    WHEN (V "nc" <? V "c" ||? V "nc" <? V "nl") ("nc" ::= V "nl") ;;
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "buf" ::= A "mem" (V "$a") ;;
     "buf$b" ::= A "mbase" (V "$a") ;;
     "buf$e" ::= A "mend" (V "$a")) ;;
    CALL "realloc" [V "buf" + 0, V "buf$b", V "buf$e", V "nc"] ;;
    ("nb" ::= G "ret_realloc" + 0 ;;
     "nb$b" ::= G "ret_realloc$b" ;;
     "nb$e" ::= G "ret_realloc$e") ;;
    WHEN (V "nb" ==? 0) (
      (("$a" ::= V "s" + 24 ;;
        ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "$v" ::= BV.bor 8 (V "x") 2 ;;
       "$a" ::= V "s" + 24 ;;
       ASSERT (V "s$b" <=? V "s" + 24 &&? V "s" + 24 + 1 <=? V "s$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      G "ret_reserve_b" ::= 0 ;;
      RET) ;;
    ("$v" ::= V "nb" ;;
     "$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "nb$b" ;;
     "mend"⟦V "$a"⟧ ::= V "nb$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= V "nc" ;;
    "$a" ::= V "s" + 16 ;;
    ASSERT (V "s$b" <=? V "s" + 16 &&? V "s" + 16 + 8 <=? V "s$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  WHEN (V "out" !=? 0) (
    ("$a" ::= V "s" + 0 ;;
     ASSERT (V "s$b" <=? V "s" + 0 &&? V "s" + 0 + 8 <=? V "s$e") ;;
     "q" ::= A "mem" (V "$a") ;;
     "q$b" ::= A "mbase" (V "$a") ;;
     "q$e" ::= A "mend" (V "$a")) ;;
    ("$a" ::= V "s" + 8 ;;
     ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
     "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    ("q" ::= V "q" + V "l" ;;
     "q$b" ::= V "q$b" ;;
     "q$e" ::= V "q$e") ;;
    "$v" ::= V "q" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
    "mbase"⟦V "$a"⟧ ::= V "q$b" ;;
    "mend"⟦V "$a"⟧ ::= V "q$e" ;;
    "mem"⟦V "$a"⟧ ::= V "$v" ;;
    "mem"⟦V "$a" + 1⟧ ::= 0 ;;
    "mem"⟦V "$a" + 2⟧ ::= 0 ;;
    "mem"⟦V "$a" + 3⟧ ::= 0 ;;
    "mem"⟦V "$a" + 4⟧ ::= 0 ;;
    "mem"⟦V "$a" + 5⟧ ::= 0 ;;
    "mem"⟦V "$a" + 6⟧ ::= 0 ;;
    "mem"⟦V "$a" + 7⟧ ::= 0 ;;
    SKIP) ;;
  G "ret_reserve_b" ::= 1 ;;
  RET

/-- The first input byte selects a decoder (`& 3`) and an encoder (`(>> 2) & 3`)
of code points: a variable-length 1- to 4-byte encoding (lead byte `0xxxxxxx`,
`110xxxxx`, `1110xxxx` or `11110xxx`, continuation bytes `10xxxxxx`), one
byte, two big-endian bytes, or four big-endian bytes. Up to 64 code points
are decoded from a view over the rest and encoded into
a growing builder (the library code, initial capacity 0), summing the
length each would take in the variable-length encoding; then the builder is
finished. A code point is valid up to 0x10ffff, outside 0xd800-0xdfff and
0xfdd0-0xfdef, and not ending in 0xfffe or 0xffff. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_open_grow" : GVar), ("ret_get_var" : GVar), ("ret_get_byte" : GVar), ("ret_get_two" : GVar), ("ret_get_four" : GVar), ("ret_var_len" : GVar), ("ret_add_var" : GVar), ("ret_add_byte" : GVar), ("ret_add_two" : GVar), ("ret_add_four" : GVar), ("ret_finish_b" : GVar), ("ret_zero_b" : GVar), ("ret_start_b" : GVar), ("ret_take_u8" : GVar), ("ret_valid_cp" : GVar), ("ret_take_u16" : GVar), ("ret_take_u32" : GVar), ("ret_add_u8" : GVar), ("ret_add_u16" : GVar), ("ret_add_u32" : GVar), ("ret_flush_b" : GVar), ("ret_drop_b" : GVar), ("ret_take_n" : GVar), ("ret_take_be" : GVar), ("ret_add_u" : GVar), ("ret_base_of" : GVar), ("ret_base_of$b" : GVar), ("ret_base_of$e" : GVar), ("ret_on_err" : GVar), ("ret_add_b" : GVar), ("ret_add_space" : GVar), ("ret_reserve_b" : GVar), ("h_stage" : GVar), ("h_k" : GVar), ("h_st" : GVar), ("h_sum" : GVar), ("h_f" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("h_b" : GVar), ("h_b$b" : GVar), ("h_b$e" : GVar), ("h_up" : GVar), ("h_up$b" : GVar), ("h_up$e" : GVar), ("h_obuf" : GVar), ("h_obuf$b" : GVar), ("h_obuf$e" : GVar), ("h_lenp" : GVar), ("h_lenp$b" : GVar), ("h_lenp$e" : GVar)]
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
    (("main", proc [] ["md", "sm", "dm", "go", "l", "r", "u", "$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("open_grow", proc ["b", "b$b", "b$e", "cap"] ["buf", "buf$b", "buf$e", "$a", "$v"] open_growBody) : PName × Proc),
    (("get_var", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["cp", "cp$b", "cp$e", "c", "v", "lb", "len", "i", "$a", "$v", "$sp"] get_varBody) : PName × Proc),
    (("get_byte", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["cp", "cp$b", "cp$e", "c", "$a", "$v", "$sp"] get_byteBody) : PName × Proc),
    (("get_two", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["cp", "cp$b", "cp$e", "c", "$a", "$v", "$sp"] get_twoBody) : PName × Proc),
    (("get_four", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["c", "$a", "$v"] get_fourBody) : PName × Proc),
    (("var_len", proc ["u"] ["$a", "$v"] var_lenBody) : PName × Proc),
    (("add_var", proc ["b", "b$b", "b$e", "u"] ["$a", "$v"] add_varBody) : PName × Proc),
    (("add_byte", proc ["b", "b$b", "b$e", "u"] ["$a", "$v"] add_byteBody) : PName × Proc),
    (("add_two", proc ["b", "b$b", "b$e", "u"] ["$a", "$v"] add_twoBody) : PName × Proc),
    (("add_four", proc ["b", "b$b", "b$e", "u"] ["$a", "$v"] add_fourBody) : PName × Proc),
    (("finish_b", proc ["b", "b$b", "b$e", "od", "od$b", "od$e", "ol", "ol$b", "ol$e"] ["buf", "buf$b", "buf$e", "z", "z$b", "z$e", "x", "l", "$a", "$v"] finish_bBody) : PName × Proc),
    (("zero_b", proc ["b", "b$b", "b$e"] ["$a", "$v"] zero_bBody) : PName × Proc),
    (("start_b", proc ["b", "b$b", "b$e", "buf", "buf$b", "buf$e", "cap", "grow"] ["z", "z$b", "z$e", "x", "$a", "$v"] start_bBody) : PName × Proc),
    (("take_u8", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["pp", "pp$b", "pp$e", "d", "d$b", "d$e", "c", "$a", "$v", "$sp"] take_u8Body) : PName × Proc),
    (("valid_cp", proc ["v"] ["$a", "$v"] valid_cpBody) : PName × Proc),
    (("take_u16", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["vp", "vp$b", "vp$e", "v", "$a", "$v", "$sp"] take_u16Body) : PName × Proc),
    (("take_u32", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["vp", "vp$b", "vp$e", "v", "$a", "$v", "$sp"] take_u32Body) : PName × Proc),
    (("add_u8", proc ["b", "b$b", "b$e", "v"] ["$a", "$v"] add_u8Body) : PName × Proc),
    (("add_u16", proc ["b", "b$b", "b$e", "v"] ["$a", "$v"] add_u16Body) : PName × Proc),
    (("add_u32", proc ["b", "b$b", "b$e", "v"] ["$a", "$v"] add_u32Body) : PName × Proc),
    (("flush_b", proc ["b", "b$b", "b$e"] [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("c" : Var), ("c$b" : Var), ("c$e" : Var), ("k" : Var), ("k$b" : Var), ("k$e" : Var), ("kb" : Var), ("kb$b" : Var), ("kb$e" : Var), ("buf" : Var), ("buf$b" : Var), ("buf$e" : Var), ("x" : Var), ("start" : Var), ("o" : Var), ("p" : Var), ("len" : Var), ("ll" : Var), ("ilb" : Var), ("eb" : Var), ("i" : Var), ("l" : Var), ("$a" : Var), ("$v" : Var)] flush_bBody) : PName × Proc),
    (("drop_b", proc ["b", "b$b", "b$e"] ["buf", "buf$b", "buf$e", "z", "z$b", "z$e", "x", "$a", "$v"] drop_bBody) : PName × Proc),
    (("take_n", proc ["s", "s$b", "s$e", "pp", "pp$b", "pp$e", "n"] ["d", "d$b", "d$e", "l", "$a", "$v"] take_nBody) : PName × Proc),
    (("take_be", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "k"] ["pp", "pp$b", "pp$e", "d", "d$b", "d$e", "r", "i", "c", "$a", "$v", "$sp"] take_beBody) : PName × Proc),
    (("add_u", proc ["b", "b$b", "b$e", "v", "ll"] ["op", "op$b", "op$e", "o", "o$b", "o$e", "i", "$a", "$v", "$sp"] add_uBody) : PName × Proc),
    (("base_of", proc ["b", "b$b", "b$e"] ["q", "q$b", "q$e", "x", "$a", "$v"] base_ofBody) : PName × Proc),
    (("on_err", proc ["b", "b$b", "b$e"] ["s", "s$b", "s$e", "z", "z$b", "z$e", "x", "$a", "$v"] on_errBody) : PName × Proc),
    (("add_b", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "len"] ["l", "$a", "$v"] add_bBody) : PName × Proc),
    (("add_space", proc ["b", "b$b", "b$e", "od", "od$b", "od$e", "len"] ["s", "s$b", "s$e", "$a", "$v"] add_spaceBody) : PName × Proc),
    (("reserve_b", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "len"] ["buf", "buf$b", "buf$e", "nb", "nb$b", "nb$e", "q", "q$b", "q$e", "l", "nl", "c", "nc", "x", "$a", "$v"] reserve_bBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T998
