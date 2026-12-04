/-
  memsafe benchmark `memsafe_981`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T981Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND MIT
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T981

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
  (CALL "galloc" [20] ;;
   (G "g_floor" ::= G "ret_galloc" + 0 ;;
    G "g_floor$b" ::= G "ret_galloc$b" ;;
    G "g_floor$e" ::= G "ret_galloc$e") ;;
   (("$v" ::= 128 ;;
     "$a" ::= G "g_floor" + 0 ;;
     ASSERT (G "g_floor$b" <=? G "g_floor" + 0 &&? G "g_floor" + 0 + 4 <=? G "g_floor$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 2048 ;;
     "$a" ::= G "g_floor" + 4 ;;
     ASSERT (G "g_floor$b" <=? G "g_floor" + 4 &&? G "g_floor" + 4 + 4 <=? G "g_floor$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 65536 ;;
     "$a" ::= G "g_floor" + 8 ;;
     ASSERT (G "g_floor$b" <=? G "g_floor" + 8 &&? G "g_floor" + 8 + 4 <=? G "g_floor$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 2097152 ;;
     "$a" ::= G "g_floor" + 12 ;;
     ASSERT (G "g_floor$b" <=? G "g_floor" + 12 &&? G "g_floor" + 12 + 4 <=? G "g_floor$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    ("$v" ::= 67108864 ;;
     "$a" ::= G "g_floor" + 16 ;;
     ASSERT (G "g_floor$b" <=? G "g_floor" + 16 &&? G "g_floor" + 16 + 4 <=? G "g_floor$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     SKIP) ;;
    SKIP) ;;
   CALL "galloc" [5] ;;
   (G "g_lead_mask" ::= G "ret_galloc" + 0 ;;
    G "g_lead_mask$b" ::= G "ret_galloc$b" ;;
    G "g_lead_mask$e" ::= G "ret_galloc$e") ;;
   ("$v" ::= 31 ;;
    "$a" ::= G "g_lead_mask" + 0 ;;
    ASSERT (G "g_lead_mask$b" <=? G "g_lead_mask" + 0 &&? G "g_lead_mask" + 0 + 1 <=? G "g_lead_mask$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 15 ;;
    "$a" ::= G "g_lead_mask" + 1 ;;
    ASSERT (G "g_lead_mask$b" <=? G "g_lead_mask" + 1 &&? G "g_lead_mask" + 1 + 1 <=? G "g_lead_mask$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 7 ;;
    "$a" ::= G "g_lead_mask" + 2 ;;
    ASSERT (G "g_lead_mask$b" <=? G "g_lead_mask" + 2 &&? G "g_lead_mask" + 2 + 1 <=? G "g_lead_mask$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 3 ;;
    "$a" ::= G "g_lead_mask" + 3 ;;
    ASSERT (G "g_lead_mask$b" <=? G "g_lead_mask" + 3 &&? G "g_lead_mask" + 3 + 1 <=? G "g_lead_mask$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 1 ;;
    "$a" ::= G "g_lead_mask" + 4 ;;
    ASSERT (G "g_lead_mask$b" <=? G "g_lead_mask" + 4 &&? G "g_lead_mask" + 4 + 1 <=? G "g_lead_mask$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   SKIP) ;;
  CALL "malloc" [BV.mul 64 (G "$n") 4] ;;
  (G "h_log" ::= G "ret_malloc" + 0 ;;
   G "h_log$b" ::= G "ret_malloc$b" ;;
   G "h_log$e" ::= G "ret_malloc$e") ;;
  IF (G "h_log" ==? 0) (
    G "h_nomem" ::= 1) (
    CALL "malloc" [8] ;;
    (G "h_next" ::= G "ret_malloc" + 0 ;;
     G "h_next$b" ::= G "ret_malloc$b" ;;
     G "h_next$e" ::= G "ret_malloc$e") ;;
    (G "h_p" ::= G "$in" + 0 ;;
     G "h_p$b" ::= G "$in$b" ;;
     G "h_p$e" ::= G "$in$e") ;;
    (G "h_end" ::= G "$in" + G "$n" ;;
     G "h_end$b" ::= G "$in$b" ;;
     G "h_end$e" ::= G "$in$e") ;;
    G "h_cnt" ::= 0 ;;
    WHILE (G "h_p" <? G "h_end") (
      G "h_room" ::= BV.cast 32 (G "h_end" - G "h_p") ;;
      WHEN (G "h_room" >=? 2147483648) (G "h_room" ::= G "h_room" - 4294967296) ;;
      CALL "take_code" [G "h_p" + 0, G "h_p$b", G "h_p$e", G "h_room", G "h_next" + 0, G "h_next$b", G "h_next$e"] ;;
      G "h_c" ::= G "ret_take_code" ;;
      IF (G "h_c" <? 0) (
        G "h_p" ::= G "h_p" + 1 ;;
        G "h_p$b" ::= G "h_p$b" ;;
        G "h_p$e" ::= G "h_p$e") (
        "$a" ::= G "h_next" + 0 ;;
        ASSERT (G "h_next$b" <=? G "h_next" + 0 &&? G "h_next" + 0 + 8 <=? G "h_next$e") ;;
        G "h_p" ::= A "mem" (V "$a") ;;
        G "h_p$b" ::= A "mbase" (V "$a") ;;
        G "h_p$e" ::= A "mend" (V "$a")) ;;
      ("$v" ::= G "h_c" ;;
       "$a" ::= G "h_log" + 4 * G "h_cnt" ;;
       ASSERT (G "h_log$b" <=? G "h_log" + 4 * G "h_cnt" &&? G "h_log" + 4 * G "h_cnt" + 4 <=? G "h_log$e") ;;
       "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
       "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
       "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
       "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
       SKIP) ;;
      G "h_cnt" ::= G "h_cnt" + 1))

def take_codeBody : Cmd :=
  ("$a" ::= V "src" + 0 ;;
   ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("src" ::= V "src" + 1 ;;
   "src$b" ::= V "src$b" ;;
   "src$e" ::= V "src$e") ;;
  WHEN (V "c" <? 128) (
    ("$v" ::= V "src" ;;
     "$a" ::= V "next" + 0 ;;
     ASSERT (V "next$b" <=? V "next" + 0 &&? V "next" + 0 + 8 <=? V "next$e") ;;
     "mbase"⟦V "$a"⟧ ::= V "src$b" ;;
     "mend"⟦V "$a"⟧ ::= V "src$e" ;;
     "mem"⟦V "$a"⟧ ::= V "$v" ;;
     "mem"⟦V "$a" + 1⟧ ::= 0 ;;
     "mem"⟦V "$a" + 2⟧ ::= 0 ;;
     "mem"⟦V "$a" + 3⟧ ::= 0 ;;
     "mem"⟦V "$a" + 4⟧ ::= 0 ;;
     "mem"⟦V "$a" + 5⟧ ::= 0 ;;
     "mem"⟦V "$a" + 6⟧ ::= 0 ;;
     "mem"⟦V "$a" + 7⟧ ::= 0 ;;
     SKIP) ;;
    G "ret_take_code" ::= V "c" ;;
    RET) ;;
  IF (V "c" >=? 192 &&? V "c" <=? 223) (
    "k" ::= 1) (
    IF (V "c" >=? 224 &&? V "c" <=? 239) (
      "k" ::= 2) (
      IF (V "c" >=? 240 &&? V "c" <=? 247) (
        "k" ::= 3) (
        IF (V "c" >=? 248 &&? V "c" <=? 251) (
          "k" ::= 4) (
          IF (V "c" >=? 252 &&? V "c" <=? 253) (
            "k" ::= 5) (
            G "ret_take_code" ::= -1 ;;
            RET))))) ;;
  WHEN (V "room" - 1 <? V "k") (
    G "ret_take_code" ::= -1 ;;
    RET) ;;
  ("$a" ::= G "g_lead_mask" + (V "k" - 1) ;;
   ASSERT (G "g_lead_mask$b" <=? G "g_lead_mask" + (V "k" - 1) &&? G "g_lead_mask" + (V "k" - 1) + 1 <=? G "g_lead_mask$e") ;;
   "m" ::= A "mem" (V "$a") + 256 * 0) ;;
  "c" ::= BV.band 32 (V "c") (V "m") ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "src" + 0 ;;
     ASSERT (V "src$b" <=? V "src" + 0 &&? V "src" + 0 + 1 <=? V "src$e") ;;
     "b" ::= A "mem" (V "$a") + 256 * 0) ;;
    ("src" ::= V "src" + 1 ;;
     "src$b" ::= V "src$b" ;;
     "src$e" ::= V "src$e") ;;
    WHEN (V "b" <? 128 ||? V "b" >=? 192) (
      G "ret_take_code" ::= -1 ;;
      RET) ;;
    "c" ::= BV.bor 32 (BV.shl 32 (V "c") 6) (BV.band 32 (V "b") 63) ;;
    "i" ::= V "i" + 1) ;;
  ("$a" ::= G "g_floor" + 4 * (V "k" - 1) ;;
   ASSERT (G "g_floor$b" <=? G "g_floor" + 4 * (V "k" - 1) &&? G "g_floor" + 4 * (V "k" - 1) + 4 <=? G "g_floor$e") ;;
   "m" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
  WHEN (V "c" <? V "m") (
    G "ret_take_code" ::= -1 ;;
    RET) ;;
  ("$v" ::= V "src" ;;
   "$a" ::= V "next" + 0 ;;
   ASSERT (V "next$b" <=? V "next" + 0 &&? V "next" + 0 + 8 <=? V "next$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "src$b" ;;
   "mend"⟦V "$a"⟧ ::= V "src$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  G "ret_take_code" ::= V "c" ;;
  RET

/-- `take_code` of the library code over the input from its start: while the
cursor is before the end, one call with `room` the bytes left (converted to a
signed 32-bit count, as the C's `int` parameter); on -1 the cursor skips one
byte, else it moves to `*next`. Each result goes to a log of `n` 32-bit
entries, checked for NULL as its size grows with the input; `next` is a
heap cell of one pointer. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_take_code" : GVar), ("h_nomem" : GVar), ("h_cnt" : GVar), ("h_room" : GVar), ("h_c" : GVar), ("g_floor" : GVar), ("g_floor$b" : GVar), ("g_floor$e" : GVar), ("g_lead_mask" : GVar), ("g_lead_mask$b" : GVar), ("g_lead_mask$e" : GVar), ("h_log" : GVar), ("h_log$b" : GVar), ("h_log$e" : GVar), ("h_next" : GVar), ("h_next$b" : GVar), ("h_next$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("h_end" : GVar), ("h_end$b" : GVar), ("h_end$e" : GVar)]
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
    ("main", proc [] ["$a", "$v"] mainBody),
    ("take_code", proc ["src", "src$b", "src$e", "room", "next", "next$b", "next$e"] ["k", "c", "b", "i", "m", "$a", "$v"] take_codeBody)]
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

end LHL.Bench.Memsafe.T981
