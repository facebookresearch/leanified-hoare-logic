/-
  memsafe benchmark `memsafe_644`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T644Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T644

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
   (CALL "calloc" [1, 584] ;;
    (G "h_cx" ::= G "ret_calloc" + 0 ;;
     G "h_cx$b" ::= G "ret_calloc$b" ;;
     G "h_cx$e" ::= G "ret_calloc$e") ;;
    ("$v" ::= G "$in" ;;
     "$a" ::= G "h_cx" + 0 ;;
     ASSERT (G "h_cx$b" <=? G "h_cx" + 0 &&? G "h_cx" + 0 + 8 <=? G "h_cx$e") ;;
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
    ("$v" ::= G "$n" ;;
     "$a" ::= G "h_cx" + 8 ;;
     ASSERT (G "h_cx$b" <=? G "h_cx" + 8 &&? G "h_cx" + 8 + 4 <=? G "h_cx$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    "$v" ::= 0 ;;
    "$a" ::= G "h_cx" + 20 ;;
    ASSERT (G "h_cx$b" <=? G "h_cx" + 20 &&? G "h_cx" + 20 + 4 <=? G "h_cx$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   (CALL "alloca" [4] ;;
    G "h_stop" ::= G "ret_alloca" + 0 ;;
    G "h_stop$b" ::= G "ret_alloca$b" ;;
    G "h_stop$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    G "h_from" ::= G "ret_alloca" + 0 ;;
    G "h_from$b" ::= G "ret_alloca$b" ;;
    G "h_from$e" ::= G "ret_alloca$e") ;;
   (CALL "alloca" [4] ;;
    G "h_to" ::= G "ret_alloca" + 0 ;;
    G "h_to$b" ::= G "ret_alloca$b" ;;
    G "h_to$e" ::= G "ret_alloca$e") ;;
   G "h_off" ::= 0 ;;
   WHILE (G "h_off" <? G "$n") (
     CALL "row_end" [G "h_off"] ;;
     G "h_e" ::= G "ret_row_end" ;;
     G "h_p" ::= G "h_off" ;;
     WHILE (G "h_p" <? G "h_e") (
       IF (G "h_p" ==? G "h_off") (
         G "h_hit" ::= 1) (
         ("$a" ::= G "$in" + (G "h_p" - 1) ;;
          ASSERT (G "$in$b" <=? G "$in" + (G "h_p" - 1) &&? G "$in" + (G "h_p" - 1) + 1 <=? G "$in$e") ;;
          G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
         IF (G "h_c" ==? 40) (
           G "h_hit" ::= 1) (
           ("$a" ::= G "$in" + (G "h_p" - 1) ;;
            ASSERT (G "$in$b" <=? G "$in" + (G "h_p" - 1) &&? G "$in" + (G "h_p" - 1) + 1 <=? G "$in$e") ;;
            G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
           IF (G "h_c" ==? 58) (G "h_hit" ::= 1) (G "h_hit" ::= 0))) ;;
       WHEN (G "h_hit" ==? 1) (
         CALL "dest_at" [G "h_cx" + 0, G "h_cx$b", G "h_cx$e", G "h_p", G "h_e", G "h_stop" + 0, G "h_stop$b", G "h_stop$e", G "h_from" + 0, G "h_from$b", G "h_from$e", G "h_to" + 0, G "h_to$b", G "h_to$e"] ;;
         G "h_r" ::= G "ret_dest_at" ;;
         G "h_count" ::= BV.add 32 (G "h_count") 1 ;;
         G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_r")) ;;
         WHEN (G "h_r" !=? 0) (
           ("$a" ::= G "h_stop" + 0 ;;
            ASSERT (G "h_stop$b" <=? G "h_stop" + 0 &&? G "h_stop" + 0 + 4 <=? G "h_stop$e") ;;
            G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
           ("$a" ::= G "h_from" + 0 ;;
            ASSERT (G "h_from$b" <=? G "h_from" + 0 &&? G "h_from" + 0 + 4 <=? G "h_from$e") ;;
            G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")) ;;
           ("$a" ::= G "h_to" + 0 ;;
            ASSERT (G "h_to$b" <=? G "h_to" + 0 &&? G "h_to" + 0 + 4 <=? G "h_to$e") ;;
            G "h_c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
           G "h_hash" ::= BV.add 32 (BV.mul 32 (G "h_hash") 31) (BV.cast 32 (G "h_c")))) ;;
       G "h_p" ::= G "h_p" + 1) ;;
     G "h_off" ::= G "h_e" + 1)) ;;
  G "stk_top" ::= V "$sp"

def dest_atBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  ("$a" ::= V "txt" + V "first" ;;
   ASSERT (V "txt$b" <=? V "txt" + V "first" &&? V "txt" + V "first" + 1 <=? V "txt$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "a" ==? 60) (
    CALL "dest_angle" [V "cx" + 0, V "cx$b", V "cx$e", V "first", V "lim", V "p_stop" + 0, V "p_stop$b", V "p_stop$e", V "p_from" + 0, V "p_from$b", V "p_from$e", V "p_to" + 0, V "p_to$b", V "p_to$e"] ;;
    G "ret_dest_at" ::= G "ret_dest_angle" ;;
    RET) (
    CALL "dest_bare" [V "cx" + 0, V "cx$b", V "cx$e", V "first", V "lim", V "p_stop" + 0, V "p_stop$b", V "p_stop$e", V "p_from" + 0, V "p_from$b", V "p_from$e", V "p_to" + 0, V "p_to$b", V "p_to$e"] ;;
    G "ret_dest_at" ::= G "ret_dest_bare" ;;
    RET)

def dest_angleBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "o" ::= V "first" ;;
  WHEN (V "lim" <=? V "o") (
    G "ret_dest_angle" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "txt" + V "o" ;;
   ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
   "a" ::= A "mem" (V "$a") + 256 * 0) ;;
  WHEN (V "a" !=? 60) (
    G "ret_dest_angle" ::= 0 ;;
    RET) ;;
  "o" ::= BV.add 32 (V "o") 1 ;;
  WHILE (V "o" <? V "lim") (
    ("esc" ::= 0 ;;
     ("$a" ::= V "txt" + V "o" ;;
      ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "a" ==? 92 &&? BV.add 32 (V "o") 1 <? V "lim") (
       ("$a" ::= V "txt" + BV.add 32 (V "o") 1 ;;
        ASSERT (V "txt$b" <=? V "txt" + BV.add 32 (V "o") 1 &&? V "txt" + BV.add 32 (V "o") 1 + 1 <=? V "txt$e") ;;
        "a" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "a" >=? 33 &&? V "a" <=? 47 ||? V "a" >=? 58 &&? V "a" <=? 64 ||? V "a" >=? 91 &&? V "a" <=? 96 ||? V "a" >=? 123 &&? V "a" <=? 126) (
         "esc" ::= 1))) ;;
    IF (V "esc" ==? 1) (
      "o" ::= BV.add 32 (V "o") 2) (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "a" ==? 13 ||? V "a" ==? 10) (
        G "ret_dest_angle" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "a" ==? 60) (
        G "ret_dest_angle" ::= 0 ;;
        RET) ;;
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      WHEN (V "a" ==? 62) (
        ("$v" ::= BV.add 32 (V "first") 1 ;;
         "$a" ::= V "p_from" + 0 ;;
         ASSERT (V "p_from$b" <=? V "p_from" + 0 &&? V "p_from" + 0 + 4 <=? V "p_from$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        ("$v" ::= V "o" ;;
         "$a" ::= V "p_to" + 0 ;;
         ASSERT (V "p_to$b" <=? V "p_to" + 0 &&? V "p_to" + 0 + 4 <=? V "p_to$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        ("$v" ::= BV.add 32 (V "o") 1 ;;
         "$a" ::= V "p_stop" + 0 ;;
         ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         SKIP) ;;
        G "ret_dest_angle" ::= 1 ;;
        RET) ;;
      "o" ::= BV.add 32 (V "o") 1)) ;;
  G "ret_dest_angle" ::= 0 ;;
  RET

def dest_bareBody : Cmd :=
  (("$a" ::= V "cx" + 0 ;;
    ASSERT (V "cx$b" <=? V "cx" + 0 &&? V "cx" + 0 + 8 <=? V "cx$e") ;;
    "txt" ::= A "mem" (V "$a") ;;
    "txt$b" ::= A "mbase" (V "$a") ;;
    "txt$e" ::= A "mend" (V "$a")) ;;
   "$a" ::= V "cx" + 8 ;;
   ASSERT (V "cx$b" <=? V "cx" + 8 &&? V "cx" + 8 + 4 <=? V "cx$e") ;;
   "tsz" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  "o" ::= V "first" ;;
  "depth" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1 &&? V "o" <? V "lim") (
    ("esc" ::= 0 ;;
     ("$a" ::= V "txt" + V "o" ;;
      ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "a" ==? 92 &&? BV.add 32 (V "o") 1 <? V "lim") (
       ("$a" ::= V "txt" + BV.add 32 (V "o") 1 ;;
        ASSERT (V "txt$b" <=? V "txt" + BV.add 32 (V "o") 1 &&? V "txt" + BV.add 32 (V "o") 1 + 1 <=? V "txt$e") ;;
        "a" ::= A "mem" (V "$a") + 256 * 0) ;;
       WHEN (V "a" >=? 33 &&? V "a" <=? 47 ||? V "a" >=? 58 &&? V "a" <=? 64 ||? V "a" >=? 91 &&? V "a" <=? 96 ||? V "a" >=? 123 &&? V "a" <=? 126) (
         "esc" ::= 1))) ;;
    IF (V "esc" ==? 1) (
      "o" ::= BV.add 32 (V "o") 2) (
      ("$a" ::= V "txt" + V "o" ;;
       ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
       "a" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "a" ==? 32 ||? V "a" ==? 9 ||? V "a" ==? 11 ||? V "a" ==? 12) (
        "go" ::= 0) (
        ("$a" ::= V "txt" + V "o" ;;
         ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
         "a" ::= A "mem" (V "$a") + 256 * 0) ;;
        IF (V "a" <=? 31 ||? V "a" ==? 127) (
          "go" ::= 0) (
          ("$a" ::= V "txt" + V "o" ;;
           ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
           "a" ::= A "mem" (V "$a") + 256 * 0) ;;
          IF (V "a" ==? 40) (
            "depth" ::= V "depth" + 1 ;;
            WHEN (V "depth" >? 32) (
              G "ret_dest_bare" ::= 0 ;;
              RET) ;;
            "o" ::= BV.add 32 (V "o") 1) (
            ("$a" ::= V "txt" + V "o" ;;
             ASSERT (V "txt$b" <=? V "txt" + V "o" &&? V "txt" + V "o" + 1 <=? V "txt$e") ;;
             "a" ::= A "mem" (V "$a") + 256 * 0) ;;
            IF (V "a" ==? 41) (
              IF (V "depth" ==? 0) (
                "go" ::= 0) (
                "depth" ::= V "depth" - 1 ;;
                "o" ::= BV.add 32 (V "o") 1)) (
              "o" ::= BV.add 32 (V "o") 1)))))) ;;
  WHEN (V "depth" !=? 0 ||? V "o" ==? V "first") (
    G "ret_dest_bare" ::= 0 ;;
    RET) ;;
  ("$v" ::= V "first" ;;
   "$a" ::= V "p_from" + 0 ;;
   ASSERT (V "p_from$b" <=? V "p_from" + 0 &&? V "p_from" + 0 + 4 <=? V "p_from$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "o" ;;
   "$a" ::= V "p_to" + 0 ;;
   ASSERT (V "p_to$b" <=? V "p_to" + 0 &&? V "p_to" + 0 + 4 <=? V "p_to$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  ("$v" ::= V "o" ;;
   "$a" ::= V "p_stop" + 0 ;;
   ASSERT (V "p_stop$b" <=? V "p_stop" + 0 &&? V "p_stop" + 0 + 4 <=? V "p_stop$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   SKIP) ;;
  G "ret_dest_bare" ::= 1 ;;
  RET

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
      IF (V "x" ==? 0) ("go" ::= 0) ("i" ::= V "i" + 1)))

def row_endBody : Cmd :=
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    IF (V "o" <? G "$n") (
      ("$a" ::= G "$in" + V "o" ;;
       ASSERT (G "$in$b" <=? G "$in" + V "o" &&? G "$in" + V "o" + 1 <=? G "$in$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * 0) ;;
      IF (V "c" ==? 10) ("go" ::= 0) ("o" ::= V "o" + 1)) (
      "go" ::= 0)) ;;
  G "ret_row_end" ::= V "o" ;;
  RET

/-- Target recognition: `dest_at(cx, first, lim, p_stop, p_from, p_to)`
recognises at `first` (the byte at `first` is read unconditionally) either
an angle form `<...>` (no line break and no `<` inside, `\` escaping a mark
character) or a bare form (no white space or control byte, `\` escaping a
mark character, balanced parentheses nested at most 32 deep, not empty),
reading below `lim`. On success the contents' bounds go to `p_from` and
`p_to`, the end to `p_stop`. The harness calls it at every line start and
after every `(` or `:` of a line, with the line's end as `lim`. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("h_hash" : GVar), ("h_count" : GVar), ("h_off" : GVar), ("h_e" : GVar), ("h_c" : GVar), ("h_r" : GVar), ("ret_row_end" : GVar), ("ret_find_char" : GVar), ("ret_find_char$b" : GVar), ("ret_find_char$e" : GVar), ("h_cx" : GVar), ("h_cx$b" : GVar), ("h_cx$e" : GVar), ("ret_dest_at" : GVar), ("ret_dest_angle" : GVar), ("ret_dest_bare" : GVar), ("h_p" : GVar), ("h_hit" : GVar), ("h_stop" : GVar), ("h_stop$b" : GVar), ("h_stop$e" : GVar), ("h_from" : GVar), ("h_from$b" : GVar), ("h_from$e" : GVar), ("h_to" : GVar), ("h_to$b" : GVar), ("h_to$e" : GVar)]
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
    (("dest_at", proc ["cx", "cx$b", "cx$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e", "p_from", "p_from$b", "p_from$e", "p_to", "p_to$b", "p_to$e"] ["txt", "txt$b", "txt$e", "tsz", "a", "$a", "$v"] dest_atBody) : PName × Proc),
    (("dest_angle", proc ["cx", "cx$b", "cx$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e", "p_from", "p_from$b", "p_from$e", "p_to", "p_to$b", "p_to$e"] ["txt", "txt$b", "txt$e", "tsz", "o", "a", "esc", "go", "$a", "$v"] dest_angleBody) : PName × Proc),
    (("dest_bare", proc ["cx", "cx$b", "cx$e", "first", "lim", "p_stop", "p_stop$b", "p_stop$e", "p_from", "p_from$b", "p_from$e", "p_to", "p_to$b", "p_to$e"] ["txt", "txt$b", "txt$e", "tsz", "o", "a", "esc", "go", "depth", "$a", "$v"] dest_bareBody) : PName × Proc),
    (("find_char", proc ["s", "s$b", "s$e", "c"] ["i", "x", "go", "$a", "$v"] find_charBody) : PName × Proc),
    (("row_end", proc ["o"] ["c", "go", "$a", "$v"] row_endBody) : PName × Proc)]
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

/-- The harness's further assumption on the entry state (the API's
documented precondition, or room for what the harness allocates). -/
def contract : Assn := fun σ =>
  σ.gv "$n" < 2 ^ 32

/-- Memory safety: no run faults from an entry state that satisfies
`memPre` and `contract`. -/
def spec : Spec where
  pre := fun σ => memPre σ ∧ contract σ
  post := fun _ _ => True

end LHL.Bench.Memsafe.T644
