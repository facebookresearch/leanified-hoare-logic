/-
  memsafe benchmark `memsafe_318`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T318Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T318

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
  CALL "malloc" [4] ;;
  (G "h_cp" ::= G "ret_malloc" + 0 ;;
   G "h_cp$b" ::= G "ret_malloc$b" ;;
   G "h_cp$e" ::= G "ret_malloc$e") ;;
  (G "h_p" ::= G "$in" + 0 ;;
   G "h_p$b" ::= G "$in$b" ;;
   G "h_p$e" ::= G "$in$e") ;;
  G "h_count" ::= 0 ;;
  G "h_h" ::= 0 ;;
  G "h_bad" ::= 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" ==? 1) (
    CALL "next_code" [G "h_p" + 0, G "h_p$b", G "h_p$e", BV.sub 64 (G "$n") (G "h_p" - G "$in"), G "h_cp" + 0, G "h_cp$b", G "h_cp$e"] ;;
    ("q" ::= G "ret_next_code" + 0 ;;
     "q$b" ::= G "ret_next_code$b" ;;
     "q$e" ::= G "ret_next_code$e") ;;
    IF (V "q" ==? 0) (
      G "h_bad" ::= 1 ;;
      "go" ::= 0) (
      IF (V "q" ==? G "h_p") (
        "go" ::= 0) (
        G "h_count" ::= BV.add 64 (G "h_count") 1 ;;
        (("$a" ::= G "h_cp" + 0 ;;
          ASSERT (G "h_cp$b" <=? G "h_cp" + 0 &&? G "h_cp" + 0 + 4 <=? G "h_cp$e") ;;
          "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
         WHEN (V "c" >=? 2147483648) ("c" ::= V "c" - 4294967296)) ;;
        G "h_h" ::= BV.add 32 (BV.mul 32 (G "h_h") 31) (BV.cast 32 (V "c")) ;;
        G "h_p" ::= V "q" + 0 ;;
        G "h_p$b" ::= V "q$b" ;;
        G "h_p$e" ::= V "q$e")))

def lead_lenBody : Cmd :=
  "u" ::= BV.cast 8 (V "b") ;;
  WHEN (V "u" <? 128) (
    G "ret_lead_len" ::= 1 ;;
    RET) ;;
  IF (V "u" >=? 128 &&? V "u" <=? 191) (
    G "ret_lead_len" ::= 0 ;;
    RET) (
    IF (V "u" ==? 192 ||? V "u" ==? 193) (
      G "ret_lead_len" ::= 0 ;;
      RET) (
      IF (V "u" >=? 194 &&? V "u" <=? 223) (
        G "ret_lead_len" ::= 2 ;;
        RET) (
        IF (V "u" >=? 224 &&? V "u" <=? 239) (
          G "ret_lead_len" ::= 3 ;;
          RET) (
          IF (V "u" >=? 240 &&? V "u" <=? 244) (
            G "ret_lead_len" ::= 4 ;;
            RET) (
            G "ret_lead_len" ::= 0 ;;
            RET)))))

def check_seqBody : Cmd :=
  "value" ::= 0 ;;
  ("$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
   "u" ::= A "mem" (V "$a") + 256 * 0) ;;
  IF (V "size" ==? 2) (
    "value" ::= BV.band 32 (V "u") 31) (
    IF (V "size" ==? 3) (
      "value" ::= BV.band 32 (V "u") 15) (
      IF (V "size" ==? 4) (
        "value" ::= BV.band 32 (V "u") 7) (
        G "ret_check_seq" ::= 0 ;;
        RET))) ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? V "size") (
    ("$a" ::= V "buf" + V "i" ;;
     ASSERT (V "buf$b" <=? V "buf" + V "i" &&? V "buf" + V "i" + 1 <=? V "buf$e") ;;
     "u" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "u" <? 128 ||? V "u" >? 191) (
      G "ret_check_seq" ::= 0 ;;
      RET) ;;
    "value" ::= V "value" * 64 + BV.band 32 (V "u") 63 ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  IF (V "value" >? 1114111) (
    G "ret_check_seq" ::= 0 ;;
    RET) (
    IF (V "value" >=? 55296 &&? V "value" <=? 57343) (
      G "ret_check_seq" ::= 0 ;;
      RET) (
      WHEN (V "size" ==? 2 &&? V "value" <? 128 ||? V "size" ==? 3 &&? V "value" <? 2048 ||? V "size" ==? 4 &&? V "value" <? 65536) (
        G "ret_check_seq" ::= 0 ;;
        RET))) ;;
  WHEN (V "cp" !=? 0) (
    "$v" ::= V "value" ;;
    "$a" ::= V "cp" + 0 ;;
    ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
  G "ret_check_seq" ::= 1 ;;
  RET

def next_codeBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("vp" ::= G "ret_alloca" + 0 ;;
    "vp$b" ::= G "ret_alloca$b" ;;
    "vp$e" ::= G "ret_alloca$e") ;;
   WHEN (V "avail" ==? 0) (
     (G "ret_next_code" ::= V "buf" + 0 ;;
      G "ret_next_code$b" ::= V "buf$b" ;;
      G "ret_next_code$e" ::= V "buf$e") ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (("$a" ::= V "buf" + 0 ;;
     ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
     "c" ::= A "mem" (V "$a") + 256 * 0) ;;
    WHEN (V "c" >=? 128) ("c" ::= V "c" - 256)) ;;
   CALL "lead_len" [V "c"] ;;
   "count" ::= G "ret_lead_len" ;;
   WHEN (V "count" ==? 0) (
     (G "ret_next_code" ::= 0 ;;
      G "ret_next_code$b" ::= 0 ;;
      G "ret_next_code$e" ::= 0) ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   IF (V "count" ==? 1) (
     ("$a" ::= V "buf" + 0 ;;
      ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
      "c" ::= A "mem" (V "$a") + 256 * 0) ;;
     "$v" ::= V "c" ;;
     "$a" ::= V "vp" + 0 ;;
     ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 4 <=? V "vp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) (
     WHEN (V "avail" <? V "count") (
       (G "ret_next_code" ::= 0 ;;
        G "ret_next_code$b" ::= 0 ;;
        G "ret_next_code$e" ::= 0) ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     CALL "check_seq" [V "buf" + 0, V "buf$b", V "buf$e", V "count", V "vp" + 0, V "vp$b", V "vp$e"] ;;
     WHEN (G "ret_check_seq" ==? 0) (
       (G "ret_next_code" ::= 0 ;;
        G "ret_next_code$b" ::= 0 ;;
        G "ret_next_code$e" ::= 0) ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   WHEN (V "cp" !=? 0) (
     (("$a" ::= V "vp" + 0 ;;
       ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 4 <=? V "vp$e") ;;
       "c" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      WHEN (V "c" >=? 2147483648) ("c" ::= V "c" - 4294967296)) ;;
     "$v" ::= V "c" ;;
     "$a" ::= V "cp" + 0 ;;
     ASSERT (V "cp$b" <=? V "cp" + 0 &&? V "cp" + 0 + 4 <=? V "cp$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
   (G "ret_next_code" ::= V "buf" + V "count" ;;
    G "ret_next_code$b" ::= V "buf$b" ;;
    G "ret_next_code$e" ::= V "buf$e") ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

/-- The decoder `next_code` of the library code from the start of the input,
with the remaining length and a 4-byte code point cell, until it returns
NULL or its argument (the empty rest). The harness counts the sequences and
hashes their values (`h * 31 + value`, 32-bit unsigned). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_put_code" : GVar), ("ret_lead_len" : GVar), ("ret_check_seq" : GVar), ("ret_check_chars" : GVar), ("ret_next_code" : GVar), ("ret_next_code$b" : GVar), ("ret_next_code$e" : GVar), ("h_count" : GVar), ("h_h" : GVar), ("h_bad" : GVar), ("h_cp" : GVar), ("h_cp$b" : GVar), ("h_cp$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar)]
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
    ("main", proc [] ["go", "c", "q", "q$b", "q$e", "$a", "$v"] mainBody),
    ("lead_len", proc ["b"] ["u", "$a", "$v"] lead_lenBody),
    ("check_seq", proc ["buf", "buf$b", "buf$e", "size", "cp", "cp$b", "cp$e"] ["i", "value", "u", "$a", "$v"] check_seqBody),
    ("next_code", proc ["buf", "buf$b", "buf$e", "avail", "cp", "cp$b", "cp$e"] ["count", "c", "vp", "vp$b", "vp$e", "$a", "$v", "$sp"] next_codeBody)]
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

end LHL.Bench.Memsafe.T318
