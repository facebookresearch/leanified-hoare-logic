/-
  memsafe benchmark `memsafe_256`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T256Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND blessing
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T256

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
   CALL "malloc" [BV.add 64 (G "$n") 8] ;;
   (G "h_buf" ::= G "ret_malloc" + 0 ;;
    G "h_buf$b" ::= G "ret_malloc$b" ;;
    G "h_buf$e" ::= G "ret_malloc$e") ;;
   IF (G "h_buf" ==? 0) (
     G "h_nomem" ::= 1) (
     CALL "memcpy" [G "h_buf" + 0, G "h_buf$b", G "h_buf$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
     CALL "memset" [G "h_buf" + G "$n", G "h_buf$b", G "h_buf$e", 0, 8] ;;
     CALL "alloca" [4] ;;
     (G "h_v" ::= G "ret_alloca" + 0 ;;
      G "h_v$b" ::= G "ret_alloca$b" ;;
      G "h_v$e" ::= G "ret_alloca$e") ;;
     G "h_h" ::= 0 ;;
     G "h_pos" ::= 0 ;;
     G "h_count" ::= 0 ;;
     G "h_k" ::= 0 ;;
     WHILE (G "h_pos" <? G "$n") (
       (G "h_p" ::= G "h_buf" + G "h_pos" ;;
        G "h_p$b" ::= G "h_buf$b" ;;
        G "h_p$e" ::= G "h_buf$e") ;;
       ("$a" ::= G "h_p" + 0 ;;
        ASSERT (G "h_p$b" <=? G "h_p" + 0 &&? G "h_p" + 0 + 1 <=? G "h_p$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "t" <? 128) (
         ("$a" ::= G "h_p" + 0 ;;
          ASSERT (G "h_p$b" <=? G "h_p" + 0 &&? G "h_p" + 0 + 1 <=? G "h_p$e") ;;
          "t" ::= A "mem" (V "$a") + 256 * 0) ;;
         ("$v" ::= V "t" ;;
          "$a" ::= G "h_v" + 0 ;;
          ASSERT (G "h_v$b" <=? G "h_v" + 0 &&? G "h_v" + 0 + 4 <=? G "h_v$e") ;;
          "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
          "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
          "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
          "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
          SKIP) ;;
         G "h_k" ::= 1) (
         CALL "read_vlq32" [G "h_p" + 0, G "h_p$b", G "h_p$e", G "h_v" + 0, G "h_v$b", G "h_v$e"] ;;
         G "h_k" ::= G "ret_read_vlq32") ;;
       ("$a" ::= G "h_v" + 0 ;;
        ASSERT (G "h_v$b" <=? G "h_v" + 0 &&? G "h_v" + 0 + 4 <=? G "h_v$e") ;;
        "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
       G "h_h" ::= BV.xor 64 (BV.mul 64 (G "h_h") 1000003) (V "t") ;;
       G "h_pos" ::= BV.add 64 (G "h_pos") (G "h_k") ;;
       G "h_count" ::= BV.add 64 (G "h_count") 1))) ;;
  G "stk_top" ::= V "$sp"

def read_vlqBody : Cmd :=
  ("$a" ::= V "p" + 0 ;;
   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
   "key" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("start" ::= V "p" + 0 ;;
   "start$b" ::= V "p$b" ;;
   "start$e" ::= V "p$e") ;;
  WHEN (V "key" >=? 128) (
    (("p" ::= V "p" + 1 ;;
      "p$b" ::= V "p$b" ;;
      "p$e" ::= V "p$e") ;;
     ("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "x" ::= A "mem" (V "$a") + 256 * 0) ;;
     "key" ::= BV.xor 64 (BV.shl 64 (V "key") 7) (V "x")) ;;
    IF (V "x" >=? 128) (
      (("p" ::= V "p" + 1 ;;
        "p$b" ::= V "p$b" ;;
        "p$e" ::= V "p$e") ;;
       ("$a" ::= V "p" + 0 ;;
        ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
        "x" ::= A "mem" (V "$a") + 256 * 0) ;;
       "key" ::= BV.xor 64 (BV.shl 64 (V "key") 7) (V "x")) ;;
      IF (V "x" >=? 128) (
        (("p" ::= V "p" + 1 ;;
          "p$b" ::= V "p$b" ;;
          "p$e" ::= V "p$e") ;;
         ("$a" ::= V "p" + 0 ;;
          ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
          "x" ::= A "mem" (V "$a") + 256 * 0) ;;
         "key" ::= BV.xor 64 (BV.xor 64 (BV.shl 64 (V "key") 7) 270548992) (V "x")) ;;
        WHEN (V "x" >=? 128) (
          (("p" ::= V "p" + 1 ;;
            "p$b" ::= V "p$b" ;;
            "p$e" ::= V "p$e") ;;
           ("$a" ::= V "p" + 0 ;;
            ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
            "x" ::= A "mem" (V "$a") + 256 * 0) ;;
           "key" ::= BV.xor 64 (BV.xor 64 (BV.shl 64 (V "key") 7) 16384) (V "x")) ;;
          WHEN (V "x" >=? 128) (
            (("p" ::= V "p" + 1 ;;
              "p$b" ::= V "p$b" ;;
              "p$e" ::= V "p$e") ;;
             ("$a" ::= V "p" + 0 ;;
              ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
              "x" ::= A "mem" (V "$a") + 256 * 0) ;;
             "key" ::= BV.xor 64 (BV.xor 64 (BV.shl 64 (V "key") 7) 16384) (V "x")) ;;
            WHEN (V "x" >=? 128) (
              (("p" ::= V "p" + 1 ;;
                "p$b" ::= V "p$b" ;;
                "p$e" ::= V "p$e") ;;
               ("$a" ::= V "p" + 0 ;;
                ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
                "x" ::= A "mem" (V "$a") + 256 * 0) ;;
               "key" ::= BV.xor 64 (BV.xor 64 (BV.shl 64 (V "key") 7) 16384) (V "x")) ;;
              WHEN (V "x" >=? 128) (
                (("p" ::= V "p" + 1 ;;
                  "p$b" ::= V "p$b" ;;
                  "p$e" ::= V "p$e") ;;
                 ("$a" ::= V "p" + 0 ;;
                  ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
                  "x" ::= A "mem" (V "$a") + 256 * 0) ;;
                 "key" ::= BV.xor 64 (BV.xor 64 (BV.shl 64 (V "key") 7) 16384) (V "x")) ;;
                WHEN (V "x" >=? 128) (
                  ("p" ::= V "p" + 1 ;;
                   "p$b" ::= V "p$b" ;;
                   "p$e" ::= V "p$e") ;;
                  ("$a" ::= V "p" + 0 ;;
                   ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
                   "x" ::= A "mem" (V "$a") + 256 * 0) ;;
                  "key" ::= BV.xor 64 (BV.xor 64 (BV.shl 64 (V "key") 8) 32768) (V "x"))))))) (
        "key" ::= BV.xor 64 (V "key") 2113536)) (
      "key" ::= BV.xor 64 (V "key") 16384)) ;;
  ("$v" ::= V "key" ;;
   "$a" ::= V "v" + 0 ;;
   ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 8 <=? V "v$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_read_vlq" ::= BV.cast 8 (BV.add 32 (BV.cast 8 (V "p" - V "start")) 1) ;;
  RET

def read_vlq32Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("v64" ::= G "ret_alloca" + 0 ;;
    "v64$b" ::= G "ret_alloca$b" ;;
    "v64$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "p" + 1 ;;
    ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (BV.band 32 (V "a") 128 ==? 0) (
     ("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "p" + 1 ;;
      ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= BV.bor 32 (BV.shl 32 (BV.band 32 (V "a") 127) 7) (V "b") ;;
      "$a" ::= V "v" + 0 ;;
      ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 4 <=? V "v$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     G "ret_read_vlq32" ::= 2 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "p" + 2 ;;
    ASSERT (V "p$b" <=? V "p" + 2 &&? V "p" + 2 + 1 <=? V "p$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * 0) ;;
   WHEN (BV.band 32 (V "a") 128 ==? 0) (
     ("$a" ::= V "p" + 0 ;;
      ASSERT (V "p$b" <=? V "p" + 0 &&? V "p" + 0 + 1 <=? V "p$e") ;;
      "a" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "p" + 1 ;;
      ASSERT (V "p$b" <=? V "p" + 1 &&? V "p" + 1 + 1 <=? V "p$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$a" ::= V "p" + 2 ;;
      ASSERT (V "p$b" <=? V "p" + 2 &&? V "p" + 2 + 1 <=? V "p$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     ("$v" ::= BV.bor 32 (BV.bor 32 (BV.shl 32 (BV.band 32 (V "a") 127) 14) (BV.shl 32 (BV.band 32 (V "b") 127) 7)) (V "c") ;;
      "$a" ::= V "v" + 0 ;;
      ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 4 <=? V "v$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
      "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
      "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
      SKIP) ;;
     G "ret_read_vlq32" ::= 3 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   CALL "read_vlq" [V "p" + 0, V "p$b", V "p$e", V "v64" + 0, V "v64$b", V "v64$e"] ;;
   "n" ::= G "ret_read_vlq" ;;
   ("$a" ::= V "v64" + 0 ;;
    ASSERT (V "v64$b" <=? V "v64" + 0 &&? V "v64" + 0 + 8 <=? V "v64$e") ;;
    "a" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$a" ::= V "v64" + 0 ;;
    ASSERT (V "v64$b" <=? V "v64" + 0 &&? V "v64" + 0 + 8 <=? V "v64$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   IF (BV.band 64 (V "a") 4294967295 !=? V "b") (
     "$v" ::= 4294967295 ;;
     "$a" ::= V "v" + 0 ;;
     ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 4 <=? V "v$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) (
     ("$a" ::= V "v64" + 0 ;;
      ASSERT (V "v64$b" <=? V "v64" + 0 &&? V "v64" + 0 + 8 <=? V "v64$e") ;;
      "t" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     "$v" ::= BV.cast 32 (V "t") ;;
     "$a" ::= V "v" + 0 ;;
     ASSERT (V "v$b" <=? V "v" + 0 &&? V "v" + 0 + 4 <=? V "v$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   G "ret_read_vlq32" ::= V "n" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- Reads the numbers of the library code one after another from the input
into a 32-bit cell: a one-byte number inline, a longer one through
`read_vlq32`. The input is copied into a buffer with 8 zero bytes after it;
a number is read at every offset reached while the offset is below the input
length. The values are folded into a 64-bit digest,
`h = (h * 1000003) ^ v`. The copy, whose size grows with the input, is
checked for NULL. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_read_vlq" : GVar), ("ret_read_vlq32" : GVar), ("ret_write_vlq" : GVar), ("ret_write_vlq_long" : GVar), ("ret_vlq_size" : GVar), ("h_nomem" : GVar), ("h_h" : GVar), ("h_pos" : GVar), ("h_count" : GVar), ("h_k" : GVar), ("h_buf" : GVar), ("h_buf$b" : GVar), ("h_buf$e" : GVar), ("h_v" : GVar), ("h_v$b" : GVar), ("h_v$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar)]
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
    ("main", proc [] ["t", "$a", "$v", "$sp"] mainBody),
    ("read_vlq", proc ["p", "p$b", "p$e", "v", "v$b", "v$e"] ["key", "x", "start", "start$b", "start$e", "$a", "$v"] read_vlqBody),
    ("read_vlq32", proc ["p", "p$b", "p$e", "v", "v$b", "v$e"] ["a", "b", "c", "n", "t", "v64", "v64$b", "v64$e", "$a", "$v", "$sp"] read_vlq32Body)]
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

end LHL.Bench.Memsafe.T256
