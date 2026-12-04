/-
  memsafe benchmark `memsafe_272`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T272Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND ISC
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T272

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
     G "h_c" ::= A "mem" (V "$a") + 256 * 0) ;;
    G "h_mode" ::= BV.bor 32 (BV.shl 32 (BV.band 32 (G "h_c") 3) 1) 1 ;;
    CALL "text_size" [BV.sub 64 (G "$n") 1, G "h_mode"] ;;
    G "h_len" ::= G "ret_text_size" ;;
    G "h_cap" ::= BV.add 64 (G "h_len") (BV.band 32 (BV.lshr 32 (G "h_c") 2) 7) ;;
    CALL "malloc" [G "h_cap"] ;;
    (G "h_out" ::= G "ret_malloc" + 0 ;;
     G "h_out$b" ::= G "ret_malloc$b" ;;
     G "h_out$e" ::= G "ret_malloc$e") ;;
    IF (G "h_out" ==? 0) (
      G "h_nomem" ::= 1) (
      CALL "to_text" [G "h_out" + 0, G "h_out$b", G "h_out$e", G "h_cap", G "$in" + 1, G "$in$b", G "$in$e", BV.sub 64 (G "$n") 1, G "h_mode"]))

def sixbit_charBody : Cmd :=
  G "ret_sixbit_char" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.band 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 26) 8) 255) (BV.add 32 (V "x") 65)) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 26) 8) 255) 255) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 52) 8) 255)) (BV.add 32 (V "x") 71))) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 52) 8) 255) 255) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 62) 8) 255)) (BV.sub 32 (V "x") 4))) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 62)) 8) 255) 255) 43)) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 63)) 8) 255) 255) 47) ;;
  RET

def sixbit_char_altBody : Cmd :=
  G "ret_sixbit_char_alt" ::= BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.bor 32 (BV.band 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 26) 8) 255) (BV.add 32 (V "x") 65)) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 26) 8) 255) 255) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 52) 8) 255)) (BV.add 32 (V "x") 71))) (BV.band 32 (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 52) 8) 255) 255) (BV.band 32 (BV.lshr 32 (BV.sub 32 (V "x") 62) 8) 255)) (BV.sub 32 (V "x") 4))) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 62)) 8) 255) 255) 45)) (BV.band 32 (BV.xor 32 (BV.band 32 (BV.lshr 32 (BV.sub 32 0 (BV.xor 32 (V "x") 63)) 8) 255) 255) 95) ;;
  RET

def text_sizeBody : Cmd :=
  CALL "check_mode" [V "mode"] ;;
  WHEN (BV.udiv 64 (V "k") 3 >? 4611686018427387902) STOP ;;
  "q" ::= BV.udiv 64 (V "k") 3 ;;
  "rest" ::= BV.sub 64 (V "k") (BV.mul 64 (V "q") 3) ;;
  IF (V "q" >? 4611686018427387902) (
    G "ret_text_size" ::= 18446744073709551615 ;;
    RET) (
    G "ret_text_size" ::= BV.add 64 (BV.add 64 (BV.mul 64 (V "q") 4) (BV.mul 64 (BV.band 64 (BV.bor 64 (V "rest") (BV.lshr 64 (V "rest") 1)) 1) (BV.sub 64 4 (BV.band 64 (BV.sub 32 0 (BV.lshr 32 (BV.band 32 (V "mode") 2) 1)) (BV.sub 64 3 (V "rest")))))) 1 ;;
    RET)

def to_textBody : Cmd :=
  "k" ::= 0 ;;
  "w" ::= 0 ;;
  "r" ::= 0 ;;
  "acc" ::= 0 ;;
  CALL "check_mode" [V "mode"] ;;
  "q" ::= BV.udiv 64 (V "src_len") 3 ;;
  WHEN (V "q" >? 4611686018427387902) STOP ;;
  "rest" ::= BV.sub 64 (V "src_len") (BV.mul 64 3 (V "q")) ;;
  "need" ::= BV.mul 64 (V "q") 4 ;;
  WHEN (V "rest" !=? 0) (
    IF (BV.band 32 (V "mode") 2 ==? 0) (
      "need" ::= BV.add 64 (V "need") 4) (
      "need" ::= BV.add 64 (V "need") (BV.add 64 2 (BV.lshr 64 (V "rest") 1)))) ;;
  WHEN (V "dst_cap" <=? V "need") STOP ;;
  IF (BV.band 32 (V "mode") 4 !=? 0) (
    WHILE (V "r" <? V "src_len") (
      ("$a" ::= V "src" + V "r" ;;
       ASSERT (V "src$b" <=? V "src" + V "r" &&? V "src" + V "r" + 1 <=? V "src$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "r" ::= BV.add 64 (V "r") 1 ;;
      "acc" ::= BV.add 32 (BV.shl 32 (V "acc") 8) (V "x") ;;
      "k" ::= BV.add 64 (V "k") 8 ;;
      WHILE (V "k" >=? 6) (
        "k" ::= BV.sub 64 (V "k") 6 ;;
        CALL "sixbit_char_alt" [BV.band 32 (BV.lshr 32 (V "acc") (V "k")) 63] ;;
        ("$v" ::= G "ret_sixbit_char_alt" ;;
         "$a" ::= V "dst" + V "w" ;;
         ASSERT (V "dst$b" <=? V "dst" + V "w" &&? V "dst" + V "w" + 1 <=? V "dst$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "w" ::= BV.add 64 (V "w") 1)) ;;
    WHEN (V "k" >? 0) (
      CALL "sixbit_char_alt" [BV.band 32 (BV.shl 32 (V "acc") (BV.sub 64 6 (V "k"))) 63] ;;
      ("$v" ::= G "ret_sixbit_char_alt" ;;
       "$a" ::= V "dst" + V "w" ;;
       ASSERT (V "dst$b" <=? V "dst" + V "w" &&? V "dst" + V "w" + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= BV.add 64 (V "w") 1)) (
    WHILE (V "r" <? V "src_len") (
      ("$a" ::= V "src" + V "r" ;;
       ASSERT (V "src$b" <=? V "src" + V "r" &&? V "src" + V "r" + 1 <=? V "src$e") ;;
       "x" ::= A "mem" (V "$a") + 256 * 0) ;;
      "r" ::= BV.add 64 (V "r") 1 ;;
      "acc" ::= BV.add 32 (BV.shl 32 (V "acc") 8) (V "x") ;;
      "k" ::= BV.add 64 (V "k") 8 ;;
      WHILE (V "k" >=? 6) (
        "k" ::= BV.sub 64 (V "k") 6 ;;
        CALL "sixbit_char" [BV.band 32 (BV.lshr 32 (V "acc") (V "k")) 63] ;;
        ("$v" ::= G "ret_sixbit_char" ;;
         "$a" ::= V "dst" + V "w" ;;
         ASSERT (V "dst$b" <=? V "dst" + V "w" &&? V "dst" + V "w" + 1 <=? V "dst$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
        "w" ::= BV.add 64 (V "w") 1)) ;;
    WHEN (V "k" >? 0) (
      CALL "sixbit_char" [BV.band 32 (BV.shl 32 (V "acc") (BV.sub 64 6 (V "k"))) 63] ;;
      ("$v" ::= G "ret_sixbit_char" ;;
       "$a" ::= V "dst" + V "w" ;;
       ASSERT (V "dst$b" <=? V "dst" + V "w" &&? V "dst" + V "w" + 1 <=? V "dst$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       SKIP) ;;
      "w" ::= BV.add 64 (V "w") 1)) ;;
  WHEN (V "need" <? V "w") STOP ;;
  WHILE (V "w" <? V "need") (
    ("$v" ::= 61 ;;
     "$a" ::= V "dst" + V "w" ;;
     ASSERT (V "dst$b" <=? V "dst" + V "w" &&? V "dst" + V "w" + 1 <=? V "dst$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "w" ::= BV.add 64 (V "w") 1) ;;
  ("$v" ::= 0 ;;
   "$a" ::= V "dst" + V "w" ;;
   ASSERT (V "dst$b" <=? V "dst" + V "w" &&? V "dst" + V "w" + 1 <=? V "dst$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  "w" ::= BV.add 64 (V "w") 1 ;;
  WHILE (V "w" <? V "dst_cap") (
    ("$v" ::= 0 ;;
     "$a" ::= V "dst" + V "w" ;;
     ASSERT (V "dst$b" <=? V "dst" + V "w" &&? V "dst" + V "w" + 1 <=? V "dst$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
    "w" ::= BV.add 64 (V "w") 1) ;;
  (G "ret_to_text" ::= V "dst" + 0 ;;
   G "ret_to_text$b" ::= V "dst$b" ;;
   G "ret_to_text$e" ::= V "dst$e") ;;
  RET

def str_findBody : Cmd :=
  "i" ::= 0 ;;
  "go" ::= 1 ;;
  (G "ret_str_find" ::= 0 ;;
   G "ret_str_find$b" ::= 0 ;;
   G "ret_str_find$e" ::= 0) ;;
  WHILE (V "go" ==? 1) (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    IF (V "x" ==? BV.cast 8 (V "ch")) (
      (G "ret_str_find" ::= V "s" + V "i" ;;
       G "ret_str_find$b" ::= V "s$b" ;;
       G "ret_str_find$e" ::= V "s$e") ;;
      "go" ::= 0) (
      IF (V "x" ==? 0) ("go" ::= 0) ("i" ::= V "i" + 1)))

def check_modeBody : Cmd :=
  WHEN (BV.band 32 (V "mode") (BV.compl 32 6) !=? 1) STOP

/-- Bytes to text of 6-bit symbols, three bytes to four symbols, in one of four
modes: bit 2 of the mode selects the second alphabet (`-` and `_` for 62 and
63 instead of `+` and `/`), bit 1 drops the trailing `=` fill. The first input
byte `c` configures the call: mode `((c & 3) << 1) | 1`, and an output buffer
of `text_size(n - 1, mode) + ((c >> 2) & 7)` bytes; the rest of the input is
converted. That buffer, whose size grows with the input, is checked for NULL. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_str_find" : GVar), ("ret_str_find$b" : GVar), ("ret_str_find$e" : GVar), ("last_error" : GVar), ("ret_sixbit_char" : GVar), ("ret_sixbit_char_alt" : GVar), ("ret_text_size" : GVar), ("ret_to_text" : GVar), ("ret_to_text$b" : GVar), ("ret_to_text$e" : GVar), ("h_short" : GVar), ("h_nomem" : GVar), ("h_c" : GVar), ("h_mode" : GVar), ("h_len" : GVar), ("h_cap" : GVar), ("h_out" : GVar), ("h_out$b" : GVar), ("h_out$e" : GVar)]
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
    (("sixbit_char", proc ["x"] ["$a", "$v"] sixbit_charBody) : PName × Proc),
    (("sixbit_char_alt", proc ["x"] ["$a", "$v"] sixbit_char_altBody) : PName × Proc),
    (("text_size", proc ["k", "mode"] ["q", "rest", "$a", "$v"] text_sizeBody) : PName × Proc),
    (("to_text", proc ["dst", "dst$b", "dst$e", "dst_cap", "src", "src$b", "src$e", "src_len", "mode"] ["k", "need", "w", "r", "q", "rest", "acc", "x", "$a", "$v"] to_textBody) : PName × Proc),
    (("str_find", proc ["s", "s$b", "s$e", "ch"] ["i", "x", "go", "$a", "$v"] str_findBody) : PName × Proc),
    (("check_mode", proc ["mode"] ["$a", "$v"] check_modeBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T272
