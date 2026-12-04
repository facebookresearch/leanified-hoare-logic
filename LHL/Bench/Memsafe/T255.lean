/-
  memsafe benchmark `memsafe_255`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T255Wf.lean`.

  SPDX-License-Identifier: Apache-2.0
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T255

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
   (CALL "malloc" [16] ;;
    G "h_c" ::= G "ret_malloc" + 0 ;;
    G "h_c$b" ::= G "ret_malloc$b" ;;
    G "h_c$e" ::= G "ret_malloc$e") ;;
   (("$v" ::= G "$in" ;;
     "$a" ::= G "h_c" + 0 ;;
     ASSERT (G "h_c$b" <=? G "h_c" + 0 &&? G "h_c" + 0 + 8 <=? G "h_c$e") ;;
     "mbase"⟦V "$a"⟧ ::= G "$in$b" ;;
     "mend"⟦V "$a"⟧ ::= G "$in$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= G "$n" ;;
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
   (CALL "malloc" [16] ;;
    G "h_seq" ::= G "ret_malloc" + 0 ;;
    G "h_seq$b" ::= G "ret_malloc$b" ;;
    G "h_seq$e" ::= G "ret_malloc$e") ;;
   (CALL "malloc" [16] ;;
    G "h_os" ::= G "ret_malloc" + 0 ;;
    G "h_os$b" ::= G "ret_malloc$b" ;;
    G "h_os$e" ::= G "ret_malloc$e") ;;
   (CALL "malloc" [16] ;;
    G "h_ext" ::= G "ret_malloc" + 0 ;;
    G "h_ext$b" ::= G "ret_malloc$b" ;;
    G "h_ext$e" ::= G "ret_malloc$e") ;;
   (CALL "alloca" [8] ;;
    G "h_ver" ::= G "ret_alloca" + 0 ;;
    G "h_ver$b" ::= G "ret_alloca$b" ;;
    G "h_ver$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    G "h_crit" ::= G "ret_alloca" + 0 ;;
    G "h_crit$b" ::= G "ret_alloca$b" ;;
    G "h_crit$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    G "h_pos" ::= G "ret_alloca" + 0 ;;
    G "h_pos$b" ::= G "ret_alloca$b" ;;
    G "h_pos$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    G "h_pext" ::= G "ret_alloca" + 0 ;;
    G "h_pext$b" ::= G "ret_alloca$b" ;;
    G "h_pext$e" ::= G "ret_alloca$e") ;;
   CALL "take_inner" [G "h_c" + 0, G "h_c$b", G "h_c$e", G "h_seq" + 0, G "h_seq$b", G "h_seq$e", 536870928] ;;
   G "h_r0" ::= G "ret_take_inner" ;;
   WHEN (G "h_r0" !=? 0) (
     CALL "get_opt_uint" [G "h_seq" + 0, G "h_seq$b", G "h_seq$e", G "h_ver" + 0, G "h_ver$b", G "h_ver$e", 2684354560, 7] ;;
     G "h_r1" ::= G "ret_get_opt_uint" ;;
     CALL "get_opt_flag" [G "h_seq" + 0, G "h_seq$b", G "h_seq$e", G "h_crit" + 0, G "h_crit$b", G "h_crit$e", 2684354561, 0] ;;
     G "h_r2" ::= G "ret_get_opt_flag" ;;
     CALL "get_opt_octets" [G "h_seq" + 0, G "h_seq$b", G "h_seq$e", G "h_os" + 0, G "h_os$b", G "h_os$e", G "h_pos" + 0, G "h_pos$b", G "h_pos$e", 2684354562] ;;
     G "h_r3" ::= G "ret_get_opt_octets" ;;
     CALL "get_opt" [G "h_seq" + 0, G "h_seq$b", G "h_seq$e", G "h_ext" + 0, G "h_ext$b", G "h_ext$e", G "h_pext" + 0, G "h_pext$b", G "h_pext$e", 2147483651] ;;
     G "h_r4" ::= G "ret_get_opt")) ;;
  G "stk_top" ::= V "$sp"

def take_innerBody : Cmd :=
  CALL "take_tagged" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", V "want", 1] ;;
  G "ret_take_inner" ::= G "ret_take_tagged" ;;
  RET

def get_opt_uintBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "ch" ::= G "ret_alloca" + 0 ;;
    "ch$b" ::= G "ret_alloca$b" ;;
    "ch$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "get_opt" [V "s" + 0, V "s$b", V "s$e", V "ch" + 0, V "ch$b", V "ch$e", V "pp" + 0, V "pp$b", V "pp$e", V "want"] ;;
   WHEN (G "ret_get_opt" ==? 0) (
     G "ret_get_opt_uint" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 4 <=? V "pp$e") ;;
    "pres" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (V "pres" !=? 0) (
     CALL "get_uint" [V "ch" + 0, V "ch$b", V "ch$e", V "out" + 0, V "out$b", V "out$e"] ;;
     WHEN (G "ret_get_uint" ==? 0) (
       G "ret_get_opt_uint" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "ch" + 8 ;;
      ASSERT (V "ch$b" <=? V "ch" + 8 &&? V "ch" + 8 + 8 <=? V "ch$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "l" !=? 0) (
       G "ret_get_opt_uint" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) (
     "$v" ::= V "dflt" ;;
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
   G "ret_get_opt_uint" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_opt_flagBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "ch" ::= G "ret_alloca" + 0 ;;
    "ch$b" ::= G "ret_alloca$b" ;;
    "ch$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [16] ;;
    "ch2" ::= G "ret_alloca" + 0 ;;
    "ch2$b" ::= G "ret_alloca$b" ;;
    "ch2$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "get_opt" [V "s" + 0, V "s$b", V "s$e", V "ch" + 0, V "ch$b", V "ch$e", V "pp" + 0, V "pp$b", V "pp$e", V "want"] ;;
   WHEN (G "ret_get_opt" ==? 0) (
     G "ret_get_opt_flag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 4 <=? V "pp$e") ;;
    "pres" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (V "pres" !=? 0) (
     CALL "take_inner" [V "ch" + 0, V "ch$b", V "ch$e", V "ch2" + 0, V "ch2$b", V "ch2$e", 1] ;;
     WHEN (G "ret_take_inner" ==? 0) (
       G "ret_get_opt_flag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "ch2" + 8 ;;
      ASSERT (V "ch2$b" <=? V "ch2" + 8 &&? V "ch2" + 8 + 8 <=? V "ch2$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "l" !=? 1) (
       G "ret_get_opt_flag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "ch" + 8 ;;
      ASSERT (V "ch$b" <=? V "ch" + 8 &&? V "ch" + 8 + 8 <=? V "ch$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "l" !=? 0) (
       G "ret_get_opt_flag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "ch2" + 0 ;;
      ASSERT (V "ch2$b" <=? V "ch2" + 0 &&? V "ch2" + 0 + 8 <=? V "ch2$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "d" + 0 ;;
      ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (V "x" ==? 0) (
       "$v" ::= 0 ;;
       "$a" ::= V "out" + 0 ;;
       ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) (
       IF (V "x" ==? 255) (
         "$v" ::= 1 ;;
         "$a" ::= V "out" + 0 ;;
         ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) (
         G "ret_get_opt_flag" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET))) (
     "$v" ::= V "dflt" ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   G "ret_get_opt_flag" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_opt_octetsBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "ch" ::= G "ret_alloca" + 0 ;;
    "ch$b" ::= G "ret_alloca$b" ;;
    "ch$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "get_opt" [V "s" + 0, V "s$b", V "s$e", V "ch" + 0, V "ch$b", V "ch$e", V "pp" + 0, V "pp$b", V "pp$e", V "want"] ;;
   WHEN (G "ret_get_opt" ==? 0) (
     G "ret_get_opt_octets" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 4 <=? V "pp$e") ;;
    "pres" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (V "pres" !=? 0) (
     ASSERT (V "out" !=? 0) ;;
     CALL "take_inner" [V "ch" + 0, V "ch$b", V "ch$e", V "out" + 0, V "out$b", V "out$e", 4] ;;
     WHEN (G "ret_take_inner" ==? 0) (
       G "ret_get_opt_octets" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "ch" + 8 ;;
      ASSERT (V "ch$b" <=? V "ch" + 8 &&? V "ch" + 8 + 8 <=? V "ch$e") ;;
      "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "l" !=? 0) (
       G "ret_get_opt_octets" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) (
     ("z" ::= 0 ;;
      "z$b" ::= 0 ;;
      "z$e" ::= 0) ;;
     ("$v" ::= V "z" ;;
      "$a" ::= V "out" + 0 ;;
      ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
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
     "$v" ::= 0 ;;
     "$a" ::= V "out" + 8 ;;
     ASSERT (V "out$b" <=? V "out" + 8 &&? V "out" + 8 + 8 <=? V "out$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
   WHEN (V "op" !=? 0) (
     ("$a" ::= V "pp" + 0 ;;
      ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 4 <=? V "pp$e") ;;
      "pres" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "$v" ::= V "pres" ;;
     "$a" ::= V "op" + 0 ;;
     ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 4 <=? V "op$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   G "ret_get_opt_octets" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_optBody : Cmd :=
  "pres" ::= 0 ;;
  CALL "peek_is" [V "s" + 0, V "s$b", V "s$e", V "want"] ;;
  WHEN (G "ret_peek_is" !=? 0) (
    CALL "take_inner" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", V "want"] ;;
    WHEN (G "ret_take_inner" ==? 0) (
      G "ret_get_opt" ::= 0 ;;
      RET) ;;
    "pres" ::= 1) ;;
  WHEN (V "op" !=? 0) (
    "$v" ::= V "pres" ;;
    "$a" ::= V "op" + 0 ;;
    ASSERT (V "op$b" <=? V "op" + 0 &&? V "op" + 0 + 4 <=? V "op$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  G "ret_get_opt" ::= 1 ;;
  RET

def take_taggedBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "hp" ::= G "ret_alloca" + 0 ;;
    "hp$b" ::= G "ret_alloca$b" ;;
    "hp$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    "tp" ::= G "ret_alloca" + 0 ;;
    "tp$b" ::= G "ret_alloca$b" ;;
    "tp$e" ::= G "ret_alloca$e") ;;
   WHEN (V "out" ==? 0) (
     CALL "alloca" [16] ;;
     "out" ::= G "ret_alloca" + 0 ;;
     "out$b" ::= G "ret_alloca$b" ;;
     "out$e" ::= G "ret_alloca$e") ;;
   CALL "take_any_item" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", V "tp" + 0, V "tp$b", V "tp$e", V "hp" + 0, V "hp$b", V "hp$e"] ;;
   WHEN (G "ret_take_any_item" ==? 0) (
     G "ret_take_tagged" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "tp" + 0 ;;
    ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "t" !=? V "want") (
     G "ret_take_tagged" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "skip" !=? 0) (
     ("$a" ::= V "hp" + 0 ;;
      ASSERT (V "hp$b" <=? V "hp" + 0 &&? V "hp" + 0 + 8 <=? V "hp$e") ;;
      "hl" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     CALL "skip_n" [V "out" + 0, V "out$b", V "out$e", V "hl"] ;;
     WHEN (G "ret_skip_n" ==? 0) (
       FAIL ;;
       G "ret_take_tagged" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   G "ret_take_tagged" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_uintBody : Cmd :=
  CALL "get_uint_tag" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", 2] ;;
  G "ret_get_uint" ::= G "ret_get_uint_tag" ;;
  RET

def peek_isBody : Cmd :=
  CALL "peek_tag" [V "s" + 0, V "s$b", V "s$e"] ;;
  "t" ::= G "ret_peek_tag" ;;
  IF (V "t" !=? 0 &&? V "t" ==? V "want") (
    G "ret_peek_is" ::= 1 ;;
    RET) (
    G "ret_peek_is" ::= 0 ;;
    RET)

def take_any_itemBody : Cmd :=
  CALL "take_item" [(V "s" + 0 : Expr), (V "s$b" : Expr), (V "s$e" : Expr), (V "out" + 0 : Expr), (V "out$b" : Expr), (V "out$e" : Expr), (V "otag" + 0 : Expr), (V "otag$b" : Expr), (V "otag$e" : Expr), (V "ohl" + 0 : Expr), (V "ohl$b" : Expr), (V "ohl$e" : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (0 : Expr), (0 : Expr)] ;;
  G "ret_take_any_item" ::= G "ret_take_item" ;;
  RET

def skip_nBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "take_n" [V "s" + 0, V "s$b", V "s$e", V "pp" + 0, V "pp$b", V "pp$e", V "n"] ;;
   G "ret_skip_n" ::= G "ret_take_n" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_uint_tagBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "bv" ::= G "ret_alloca" + 0 ;;
    "bv$b" ::= G "ret_alloca$b" ;;
    "bv$e" ::= G "ret_alloca$e") ;;
   CALL "take_inner" [V "s" + 0, V "s$b", V "s$e", V "bv" + 0, V "bv$b", V "bv$e", V "want"] ;;
   WHEN (G "ret_take_inner" ==? 0) (
     G "ret_get_uint_tag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "uint_ok" [V "bv" + 0, V "bv$b", V "bv$e"] ;;
   WHEN (G "ret_uint_ok" ==? 0) (
     G "ret_get_uint_tag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= 0 ;;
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
   ("$a" ::= V "bv" + 0 ;;
    ASSERT (V "bv$b" <=? V "bv" + 0 &&? V "bv" + 0 + 8 <=? V "bv$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "bv" + 8 ;;
    ASSERT (V "bv$b" <=? V "bv" + 8 &&? V "bv" + 8 + 8 <=? V "bv$e") ;;
    "l" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   "i" ::= 0 ;;
   WHILE (V "i" <? V "l") (
     ("$a" ::= V "out" + 0 ;;
      ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
      "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (BV.lshr 64 (V "o") 56 !=? 0) (
       G "ret_get_uint_tag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "out" + 0 ;;
      ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
      "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     ("$v" ::= BV.shl 64 (V "o") 8 ;;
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
     ("$a" ::= V "out" + 0 ;;
      ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
      "o" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     ("$a" ::= V "d" + V "i" ;;
      ASSERT (V "d$b" <=? V "d" + V "i" &&? V "d" + V "i" + 1 <=? V "d$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= BV.bor 64 (V "o") (V "c") ;;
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
     "i" ::= BV.add 64 (V "i") 1) ;;
   G "ret_get_uint_tag" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def peek_tagBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "cp" ::= G "ret_alloca" + 0 ;;
    "cp$b" ::= G "ret_alloca$b" ;;
    "cp$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "cp" + 0, V "cp$b", V "cp$e", V "s" + 0, V "s$b", V "s$e", 16] ;;
   (CALL "alloca" [4] ;;
    "tp" ::= G "ret_alloca" + 0 ;;
    "tp$b" ::= G "ret_alloca$b" ;;
    "tp$e" ::= G "ret_alloca$e") ;;
   CALL "take_tag" [V "cp" + 0, V "cp$b", V "cp$e", V "tp" + 0, V "tp$b", V "tp$e"] ;;
   WHEN (G "ret_take_tag" ==? 0) (
     G "ret_peek_tag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "tp" + 0 ;;
    ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
    "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   G "ret_peek_tag" ::= V "t" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def take_itemBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "hd" ::= G "ret_alloca" + 0 ;;
    "hd$b" ::= G "ret_alloca$b" ;;
    "hd$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "hd" + 0, V "hd$b", V "hd$e", V "s" + 0, V "s$b", V "s$e", 16] ;;
   WHEN (V "out" ==? 0) (
     CALL "alloca" [16] ;;
     "out" ::= G "ret_alloca" + 0 ;;
     "out$b" ::= G "ret_alloca$b" ;;
     "out$e" ::= G "ret_alloca$e") ;;
   IF (V "ber" !=? 0) (
     ("$v" ::= 0 ;;
      "$a" ::= V "found" + 0 ;;
      ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     "$v" ::= 0 ;;
     "$a" ::= V "open" + 0 ;;
     ASSERT (V "open$b" <=? V "open" + 0 &&? V "open" + 0 + 4 <=? V "open$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) (
     ASSERT (V "found" ==? 0) ;;
     ASSERT (V "open" ==? 0)) ;;
   (CALL "alloca" [4] ;;
    "tp" ::= G "ret_alloca" + 0 ;;
    "tp$b" ::= G "ret_alloca$b" ;;
    "tp$e" ::= G "ret_alloca$e") ;;
   CALL "take_tag" [V "hd" + 0, V "hd$b", V "hd$e", V "tp" + 0, V "tp$b", V "tp$e"] ;;
   WHEN (G "ret_take_tag" ==? 0) (
     G "ret_take_item" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "otag" !=? 0) (
     ("$a" ::= V "tp" + 0 ;;
      ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
     "$v" ::= V "t" ;;
     "$a" ::= V "otag" + 0 ;;
     ASSERT (V "otag$b" <=? V "otag" + 0 &&? V "otag" + 0 + 4 <=? V "otag$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   (CALL "alloca" [1] ;;
    "lbp" ::= G "ret_alloca" + 0 ;;
    "lbp$b" ::= G "ret_alloca$b" ;;
    "lbp$e" ::= G "ret_alloca$e") ;;
   CALL "take_u8" [V "hd" + 0, V "hd$b", V "hd$e", V "lbp" + 0, V "lbp$b", V "lbp$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_take_item" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "s" + 8 ;;
    ASSERT (V "s$b" <=? V "s" + 8 &&? V "s" + 8 + 8 <=? V "s$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "hd" + 8 ;;
    ASSERT (V "hd$b" <=? V "hd" + 8 &&? V "hd" + 8 + 8 <=? V "hd$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   "hl" ::= BV.sub 64 (V "a") (V "b") ;;
   ("$a" ::= V "lbp" + 0 ;;
    ASSERT (V "lbp$b" <=? V "lbp" + 0 &&? V "lbp" + 0 + 1 <=? V "lbp$e") ;;
    "lb" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (BV.band 8 (V "lb") 128 ==? 0) (
     ("$a" ::= V "lbp" + 0 ;;
      ASSERT (V "lbp$b" <=? V "lbp" + 0 &&? V "lbp" + 0 + 1 <=? V "lbp$e") ;;
      "lb" ::= A "mem" (V "$a") + 256 * 0) ;;
     "len" ::= BV.add 64 (V "lb") (V "hl") ;;
     WHEN (V "ohl" !=? 0) (
       "$v" ::= V "hl" ;;
       "$a" ::= V "ohl" + 0 ;;
       ASSERT (V "ohl$b" <=? V "ohl" + 0 &&? V "ohl" + 0 + 8 <=? V "ohl$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP)) (
     ("$a" ::= V "lbp" + 0 ;;
      ASSERT (V "lbp$b" <=? V "lbp" + 0 &&? V "lbp" + 0 + 1 <=? V "lbp$e") ;;
      "lb" ::= A "mem" (V "$a") + 256 * 0) ;;
     "nb" ::= BV.band 8 (V "lb") 127 ;;
     (CALL "alloca" [8] ;;
      "lp" ::= G "ret_alloca" + 0 ;;
      "lp$b" ::= G "ret_alloca$b" ;;
      "lp$e" ::= G "ret_alloca$e") ;;
     "isopen" ::= 0 ;;
     WHEN (V "ber" !=? 0) (
       ("$a" ::= V "tp" + 0 ;;
        ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       WHEN (BV.band 32 (V "t") 536870912 !=? 0 &&? V "nb" ==? 0) ("isopen" ::= 1)) ;;
     WHEN (V "isopen" ==? 1) (
       WHEN (V "ohl" !=? 0) (
         "$v" ::= V "hl" ;;
         "$a" ::= V "ohl" + 0 ;;
         ASSERT (V "ohl$b" <=? V "ohl" + 0 &&? V "ohl" + 0 + 8 <=? V "ohl$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
       ("$v" ::= 1 ;;
        "$a" ::= V "found" + 0 ;;
        ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       ("$v" ::= 1 ;;
        "$a" ::= V "open" + 0 ;;
        ASSERT (V "open$b" <=? V "open" + 0 &&? V "open" + 0 + 4 <=? V "open$e") ;;
        "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
        "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
        "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
        "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
        SKIP) ;;
       CALL "take_sub" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", V "hl"] ;;
       G "ret_take_item" ::= G "ret_take_sub" ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     WHEN (V "nb" ==? 0 ||? V "nb" >? 4) (
       G "ret_take_item" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     CALL "take_be" [V "hd" + 0, V "hd$b", V "hd$e", V "lp" + 0, V "lp$b", V "lp$e", V "nb"] ;;
     WHEN (G "ret_take_be" ==? 0) (
       G "ret_take_item" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "lp" + 0 ;;
      ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
      "l64" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "l64" <? 128) (
       IF (V "ber" !=? 0) (
         "$v" ::= 1 ;;
         "$a" ::= V "found" + 0 ;;
         ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) (
         G "ret_take_item" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$a" ::= V "lp" + 0 ;;
      ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
      "l64" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (BV.lshr 64 (V "l64") (BV.mul 64 (BV.sub 64 (V "nb") 1) 8) ==? 0) (
       IF (V "ber" !=? 0) (
         "$v" ::= 1 ;;
         "$a" ::= V "found" + 0 ;;
         ASSERT (V "found$b" <=? V "found" + 0 &&? V "found" + 0 + 4 <=? V "found$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) (
         G "ret_take_item" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$a" ::= V "lp" + 0 ;;
      ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 8 <=? V "lp$e") ;;
      "len" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (BV.add 64 (BV.add 64 (V "len") (V "hl")) (V "nb") <? V "len") (
       G "ret_take_item" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "len" ::= BV.add 64 (V "len") (BV.add 64 (V "hl") (V "nb")) ;;
     WHEN (V "ohl" !=? 0) (
       "$v" ::= BV.add 64 (V "hl") (V "nb") ;;
       "$a" ::= V "ohl" + 0 ;;
       ASSERT (V "ohl$b" <=? V "ohl" + 0 &&? V "ohl" + 0 + 8 <=? V "ohl$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
       "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
       "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
       "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
       SKIP)) ;;
   CALL "take_sub" [V "s" + 0, V "s$b", V "s$e", V "out" + 0, V "out$b", V "out$e", V "len"] ;;
   G "ret_take_item" ::= G "ret_take_sub" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

def uint_okBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [4] ;;
    "np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   CALL "int_ok" [V "s" + 0, V "s$b", V "s$e", V "np" + 0, V "np$b", V "np$e"] ;;
   WHEN (G "ret_int_ok" ==? 0) (
     G "ret_uint_ok" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 4 <=? V "np$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (V "x" ==? 0) (
     G "ret_uint_ok" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     G "ret_uint_ok" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
  G "stk_top" ::= V "$sp"

def take_tagBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [1] ;;
    "bp" ::= G "ret_alloca" + 0 ;;
    "bp$b" ::= G "ret_alloca$b" ;;
    "bp$e" ::= G "ret_alloca$e") ;;
   CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "bp" + 0, V "bp$b", V "bp$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_take_tag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "bp" + 0 ;;
    ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "t" ::= BV.shl 32 (BV.band 32 (V "b") 224) 24 ;;
   ("$a" ::= V "bp" + 0 ;;
    ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   "num" ::= BV.band 32 (V "b") 31 ;;
   WHEN (V "num" ==? 31) (
     (CALL "alloca" [8] ;;
      "vp" ::= G "ret_alloca" + 0 ;;
      "vp$b" ::= G "ret_alloca$b" ;;
      "vp$e" ::= G "ret_alloca$e") ;;
     CALL "take_b128" [V "s" + 0, V "s$b", V "s$e", V "vp" + 0, V "vp$b", V "vp$e"] ;;
     WHEN (G "ret_take_b128" ==? 0) (
       G "ret_take_tag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "vp" + 0 ;;
      ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "v" >? 536870911) (
       G "ret_take_tag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "vp" + 0 ;;
      ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     WHEN (V "v" <? 31) (
       G "ret_take_tag" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     ("$a" ::= V "vp" + 0 ;;
      ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
      "v" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "num" ::= BV.cast 32 (V "v")) ;;
   "t" ::= BV.bor 32 (V "t") (V "num") ;;
   WHEN (BV.band 32 (V "t") (BV.compl 32 536870912) ==? 0) (
     G "ret_take_tag" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= V "t" ;;
    "$a" ::= V "out" + 0 ;;
    ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 4 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_take_tag" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

def take_subBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [8] ;;
    "pp" ::= G "ret_alloca" + 0 ;;
    "pp$b" ::= G "ret_alloca$b" ;;
    "pp$e" ::= G "ret_alloca$e") ;;
   CALL "take_n" [V "s" + 0, V "s$b", V "s$e", V "pp" + 0, V "pp$b", V "pp$e", V "n"] ;;
   WHEN (G "ret_take_n" ==? 0) (
     G "ret_take_sub" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "pp" + 0 ;;
    ASSERT (V "pp$b" <=? V "pp" + 0 &&? V "pp" + 0 + 8 <=? V "pp$e") ;;
    "v" ::= A "mem" (V "$a") ;;
    "v$b" ::= A "mbase" (V "$a") ;;
    "v$e" ::= A "mend" (V "$a")) ;;
   (("$v" ::= V "v" ;;
     "$a" ::= V "out" + 0 ;;
     ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "v$b" ;;
     "mend"⟦V "$a"⟧ ::= V "v$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    "$v" ::= V "n" ;;
    "$a" ::= V "out" + 8 ;;
    ASSERT (V "out$b" <=? V "out" + 8 &&? V "out" + 8 + 8 <=? V "out$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_take_sub" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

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

def int_okBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ((CALL "alloca" [16] ;;
    "cp" ::= G "ret_alloca" + 0 ;;
    "cp$b" ::= G "ret_alloca$b" ;;
    "cp$e" ::= G "ret_alloca$e") ;;
   CALL "memcpy" [V "cp" + 0, V "cp$b", V "cp$e", V "s" + 0, V "s$b", V "s$e", 16] ;;
   (CALL "alloca" [1] ;;
    "fp" ::= G "ret_alloca" + 0 ;;
    "fp$b" ::= G "ret_alloca$b" ;;
    "fp$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [1] ;;
    "sp2" ::= G "ret_alloca" + 0 ;;
    "sp2$b" ::= G "ret_alloca$b" ;;
    "sp2$e" ::= G "ret_alloca$e") ;;
   CALL "take_u8" [V "cp" + 0, V "cp$b", V "cp$e", V "fp" + 0, V "fp$b", V "fp$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_int_ok" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "neg" !=? 0) (
     ("$a" ::= V "fp" + 0 ;;
      ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 1 <=? V "fp$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (BV.band 8 (V "a") 128 !=? 0) (
       "$v" ::= 1 ;;
       "$a" ::= V "neg" + 0 ;;
       ASSERT (V "neg$b" <=? V "neg" + 0 &&? V "neg" + 0 + 4 <=? V "neg$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) (
       "$v" ::= 0 ;;
       "$a" ::= V "neg" + 0 ;;
       ASSERT (V "neg$b" <=? V "neg" + 0 &&? V "neg" + 0 + 4 <=? V "neg$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP)) ;;
   CALL "take_u8" [V "cp" + 0, V "cp$b", V "cp$e", V "sp2" + 0, V "sp2$b", V "sp2$e"] ;;
   WHEN (G "ret_take_u8" ==? 0) (
     G "ret_int_ok" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "b" ::= 0 ;;
   ("$a" ::= V "fp" + 0 ;;
    ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 1 <=? V "fp$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (V "a" ==? 0) (
     ("$a" ::= V "sp2" + 0 ;;
      ASSERT (V "sp2$b" <=? V "sp2" + 0 &&? V "sp2" + 0 + 1 <=? V "sp2$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (BV.band 8 (V "c") 128 ==? 0) ("b" ::= 1)) ;;
   WHEN (V "b" ==? 0) (
     ("$a" ::= V "fp" + 0 ;;
      ASSERT (V "fp$b" <=? V "fp" + 0 &&? V "fp" + 0 + 1 <=? V "fp$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "a" ==? 255) (
       ("$a" ::= V "sp2" + 0 ;;
        ASSERT (V "sp2$b" <=? V "sp2" + 0 &&? V "sp2" + 0 + 1 <=? V "sp2$e") ;;
        "c" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (BV.band 8 (V "c") 128 !=? 0) ("b" ::= 1))) ;;
   WHEN (V "b" ==? 1) (
     G "ret_int_ok" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   G "ret_int_ok" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def take_b128Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  ("v" ::= 0 ;;
   (CALL "alloca" [1] ;;
    "bp" ::= G "ret_alloca" + 0 ;;
    "bp$b" ::= G "ret_alloca$b" ;;
    "bp$e" ::= G "ret_alloca$e") ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     CALL "take_u8" [V "s" + 0, V "s$b", V "s$e", V "bp" + 0, V "bp$b", V "bp$e"] ;;
     WHEN (G "ret_take_u8" ==? 0) (
       G "ret_take_b128" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     WHEN (BV.lshr 64 (V "v") 57 !=? 0) (
       G "ret_take_b128" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     WHEN (V "v" ==? 0) (
       ("$a" ::= V "bp" + 0 ;;
        ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
        "b" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "b" ==? 128) (
         G "ret_take_b128" ::= 0 ;;
         G "stk_top" ::= V "$sp" ;;
         RET)) ;;
     ("$a" ::= V "bp" + 0 ;;
      ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     "v" ::= BV.bor 64 (BV.shl 64 (V "v") 7) (BV.band 8 (V "b") 127) ;;
     ("$a" ::= V "bp" + 0 ;;
      ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (BV.band 8 (V "b") 128 ==? 0) ("go" ::= 0)) ;;
   ("$v" ::= V "v" ;;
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
   G "ret_take_b128" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- A view over the whole input; a constructed sequence is read from it, then four optional fields from its contents: an
unsigned integer under the constructed tag `[0]` (default 7), a boolean under
`[1]` (default 0), an octet string under `[2]`, and any contents under the
primitive tag `[3]`. Results, values, presence flags and lengths are kept for
printing. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_take_inner" : GVar), ("ret_get_opt_uint" : GVar), ("ret_get_opt_flag" : GVar), ("ret_get_opt_octets" : GVar), ("ret_get_opt" : GVar), ("ret_take_tagged" : GVar), ("ret_get_uint" : GVar), ("ret_peek_is" : GVar), ("ret_take_any_item" : GVar), ("ret_skip_n" : GVar), ("ret_get_uint_tag" : GVar), ("ret_peek_tag" : GVar), ("ret_take_item" : GVar), ("ret_take_n" : GVar), ("ret_uint_ok" : GVar), ("ret_take_tag" : GVar), ("ret_take_u8" : GVar), ("ret_take_sub" : GVar), ("ret_take_be" : GVar), ("ret_int_ok" : GVar), ("ret_take_b128" : GVar), ("h_r0" : GVar), ("h_r1" : GVar), ("h_r2" : GVar), ("h_r3" : GVar), ("h_r4" : GVar), ("h_c" : GVar), ("h_c$b" : GVar), ("h_c$e" : GVar), ("h_seq" : GVar), ("h_seq$b" : GVar), ("h_seq$e" : GVar), ("h_os" : GVar), ("h_os$b" : GVar), ("h_os$e" : GVar), ("h_ext" : GVar), ("h_ext$b" : GVar), ("h_ext$e" : GVar), ("h_ver" : GVar), ("h_ver$b" : GVar), ("h_ver$e" : GVar), ("h_crit" : GVar), ("h_crit$b" : GVar), ("h_crit$e" : GVar), ("h_pos" : GVar), ("h_pos$b" : GVar), ("h_pos$e" : GVar), ("h_pext" : GVar), ("h_pext$b" : GVar), ("h_pext$e" : GVar)]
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
    (("main", proc [] ["$a", "$v", "$sp"] mainBody) : PName × Proc),
    (("take_inner", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "want"] ["$a", "$v"] take_innerBody) : PName × Proc),
    (("get_opt_uint", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "want", "dflt"] ["ch", "ch$b", "ch$e", "pp", "pp$b", "pp$e", "pres", "l", "$a", "$v", "$sp"] get_opt_uintBody) : PName × Proc),
    (("get_opt_flag", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "want", "dflt"] [("ch" : Var), ("ch$b" : Var), ("ch$e" : Var), ("ch2" : Var), ("ch2$b" : Var), ("ch2$e" : Var), ("pp" : Var), ("pp$b" : Var), ("pp$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("pres" : Var), ("l" : Var), ("x" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] get_opt_flagBody) : PName × Proc),
    (("get_opt_octets", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "op", "op$b", "op$e", "want"] ["ch", "ch$b", "ch$e", "pp", "pp$b", "pp$e", "z", "z$b", "z$e", "pres", "l", "$a", "$v", "$sp"] get_opt_octetsBody) : PName × Proc),
    (("get_opt", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "op", "op$b", "op$e", "want"] ["pres", "$a", "$v"] get_optBody) : PName × Proc),
    (("take_tagged", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "want", "skip"] ["hp", "hp$b", "hp$e", "tp", "tp$b", "tp$e", "t", "hl", "$a", "$v", "$sp"] take_taggedBody) : PName × Proc),
    (("get_uint", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["$a", "$v"] get_uintBody) : PName × Proc),
    (("peek_is", proc ["s", "s$b", "s$e", "want"] ["t", "$a", "$v"] peek_isBody) : PName × Proc),
    (("take_any_item", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "otag", "otag$b", "otag$e", "ohl", "ohl$b", "ohl$e"] ["$a", "$v"] take_any_itemBody) : PName × Proc),
    (("skip_n", proc ["s", "s$b", "s$e", "n"] ["pp", "pp$b", "pp$e", "$a", "$v", "$sp"] skip_nBody) : PName × Proc),
    (("get_uint_tag", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "want"] ["bv", "bv$b", "bv$e", "d", "d$b", "d$e", "l", "i", "o", "c", "$a", "$v", "$sp"] get_uint_tagBody) : PName × Proc),
    (("peek_tag", proc ["s", "s$b", "s$e"] ["cp", "cp$b", "cp$e", "tp", "tp$b", "tp$e", "t", "$a", "$v", "$sp"] peek_tagBody) : PName × Proc),
    (("take_item", proc [("s" : Var), ("s$b" : Var), ("s$e" : Var), ("out" : Var), ("out$b" : Var), ("out$e" : Var), ("otag" : Var), ("otag$b" : Var), ("otag$e" : Var), ("ohl" : Var), ("ohl$b" : Var), ("ohl$e" : Var), ("found" : Var), ("found$b" : Var), ("found$e" : Var), ("open" : Var), ("open$b" : Var), ("open$e" : Var), ("ber" : Var)] [("hd" : Var), ("hd$b" : Var), ("hd$e" : Var), ("tp" : Var), ("tp$b" : Var), ("tp$e" : Var), ("lbp" : Var), ("lbp$b" : Var), ("lbp$e" : Var), ("lp" : Var), ("lp$b" : Var), ("lp$e" : Var), ("t" : Var), ("lb" : Var), ("hl" : Var), ("len" : Var), ("nb" : Var), ("l64" : Var), ("a" : Var), ("b" : Var), ("isopen" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] take_itemBody) : PName × Proc),
    (("take_n", proc ["s", "s$b", "s$e", "pp", "pp$b", "pp$e", "n"] ["d", "d$b", "d$e", "l", "$a", "$v"] take_nBody) : PName × Proc),
    (("uint_ok", proc ["s", "s$b", "s$e"] ["np", "np$b", "np$e", "x", "$a", "$v", "$sp"] uint_okBody) : PName × Proc),
    (("take_tag", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["bp", "bp$b", "bp$e", "vp", "vp$b", "vp$e", "b", "t", "num", "v", "$a", "$v", "$sp"] take_tagBody) : PName × Proc),
    (("take_u8", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["pp", "pp$b", "pp$e", "d", "d$b", "d$e", "c", "$a", "$v", "$sp"] take_u8Body) : PName × Proc),
    (("take_sub", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "n"] ["pp", "pp$b", "pp$e", "v", "v$b", "v$e", "$a", "$v", "$sp"] take_subBody) : PName × Proc),
    (("take_be", proc ["s", "s$b", "s$e", "out", "out$b", "out$e", "k"] ["pp", "pp$b", "pp$e", "d", "d$b", "d$e", "r", "i", "c", "$a", "$v", "$sp"] take_beBody) : PName × Proc),
    (("int_ok", proc ["s", "s$b", "s$e", "neg", "neg$b", "neg$e"] ["cp", "cp$b", "cp$e", "fp", "fp$b", "fp$e", "sp2", "sp2$b", "sp2$e", "a", "b", "c", "$a", "$v", "$sp"] int_okBody) : PName × Proc),
    (("take_b128", proc ["s", "s$b", "s$e", "out", "out$b", "out$e"] ["bp", "bp$b", "bp$e", "v", "b", "go", "$a", "$v", "$sp"] take_b128Body) : PName × Proc)]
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

end LHL.Bench.Memsafe.T255
