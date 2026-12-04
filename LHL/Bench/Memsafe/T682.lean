/-
  memsafe benchmark `memsafe_682`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T682Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND BSD-3-Clause
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T682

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
    CALL "galloc" [128] ;;
    (G "g_ent" ::= G "ret_galloc" + 0 ;;
     G "g_ent$b" ::= G "ret_galloc$b" ;;
     G "g_ent$e" ::= G "ret_galloc$e") ;;
    CALL "malloc" [16] ;;
    (G "h_f" ::= G "ret_malloc" + 0 ;;
     G "h_f$b" ::= G "ret_malloc$b" ;;
     G "h_f$e" ::= G "ret_malloc$e") ;;
    ("$v" ::= G "$in" ;;
     "$a" ::= G "h_f" + 0 ;;
     ASSERT (G "h_f$b" <=? G "h_f" + 0 &&? G "h_f" + 0 + 8 <=? G "h_f$e") ;;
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
     "$a" ::= G "h_f" + 8 ;;
     ASSERT (G "h_f$b" <=? G "h_f" + 8 &&? G "h_f" + 8 + 8 <=? G "h_f$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
    G "h_count" ::= 0 ;;
    G "h_hash" ::= 0 ;;
    CALL "next_entry" [G "h_f" + 0, G "h_f$b", G "h_f$e"] ;;
    (G "h_e" ::= G "ret_next_entry" + 0 ;;
     G "h_e$b" ::= G "ret_next_entry$b" ;;
     G "h_e$e" ::= G "ret_next_entry$e") ;;
    WHILE (G "h_e" !=? 0) (
      G "h_count" ::= BV.add 32 (G "h_count") 1 ;;
      ("$a" ::= G "h_e" + 0 ;;
       "$v" ::= 6 ;;
       ASSERT (V "$v" >=? 0 &&? G "h_e$b" <=? V "$a" &&? V "$a" + V "$v" <=? G "h_e$e") ;;
       G "h_p" ::= V "$a" ;;
       G "h_p$b" ::= V "$a" ;;
       G "h_p$e" ::= V "$a" + V "$v") ;;
      CALL "fold_bytes" [G "h_hash", G "h_p" + 0, G "h_p$b", G "h_p$e", 6] ;;
      G "h_hash" ::= G "ret_fold_bytes" ;;
      ("$a" ::= G "h_e" + 6 ;;
       "$v" ::= 122 ;;
       ASSERT (V "$v" >=? 0 &&? G "h_e$b" <=? V "$a" &&? V "$a" + V "$v" <=? G "h_e$e") ;;
       G "h_p" ::= V "$a" ;;
       G "h_p$b" ::= V "$a" ;;
       G "h_p$e" ::= V "$a" + V "$v") ;;
      CALL "strlen" [G "h_p" + 0, G "h_p$b", G "h_p$e"] ;;
      CALL "fold_bytes" [G "h_hash", G "h_p" + 0, G "h_p$b", G "h_p$e", G "ret_strlen"] ;;
      G "h_hash" ::= G "ret_fold_bytes" ;;
      CALL "next_entry" [G "h_f" + 0, G "h_f$b", G "h_f$e"] ;;
      G "h_e" ::= G "ret_next_entry" + 0 ;;
      G "h_e$b" ::= G "ret_next_entry$b" ;;
      G "h_e$e" ::= G "ret_next_entry$e"))

def next_entryBody : Cmd :=
  CALL "memset" [G "g_ent" + 0, G "g_ent$b", G "g_ent$e", 0, 128] ;;
  WHILE (1 ==? 1) (
    CALL "skip_blanks" [V "f" + 0, V "f$b", V "f$e"] ;;
    "c" ::= G "ret_skip_blanks" ;;
    WHEN (V "c" ==? -1) (
      (G "ret_next_entry" ::= 0 ;;
       G "ret_next_entry$b" ::= 0 ;;
       G "ret_next_entry$e" ::= 0) ;;
      RET) ;;
    WHEN (V "c" !=? 10) (
      IF (!? (V "c" >=? 48 &&? V "c" <=? 57 ||? V "c" >=? 65 &&? V "c" <=? 70 ||? V "c" >=? 97 &&? V "c" <=? 102)) (
        CALL "skip_to_eol" [V "f" + 0, V "f$b", V "f$e"] ;;
        "c" ::= G "ret_skip_to_eol" ;;
        WHEN (V "c" ==? -1) (
          (G "ret_next_entry" ::= 0 ;;
           G "ret_next_entry$b" ::= 0 ;;
           G "ret_next_entry$e" ::= 0) ;;
          RET)) (
        ("i" ::= 0 ;;
         "brk" ::= 0 ;;
         WHILE (V "i" <? 6 &&? V "brk" ==? 0) (
           CALL "hex_val" [BV.cast 8 (V "c")] ;;
           "d" ::= G "ret_hex_val" ;;
           (CALL "get_byte" [V "f" + 0, V "f$b", V "f$e"] ;;
            "c" ::= G "ret_get_byte" ;;
            WHEN (V "c" ==? -1) (
              (G "ret_next_entry" ::= 0 ;;
               G "ret_next_entry$b" ::= 0 ;;
               G "ret_next_entry$e" ::= 0) ;;
              RET)) ;;
           WHEN (V "c" >=? 48 &&? V "c" <=? 57 ||? V "c" >=? 65 &&? V "c" <=? 70 ||? V "c" >=? 97 &&? V "c" <=? 102) (
             "d" ::= BV.cast 8 (BV.shl 32 (V "d") 4) ;;
             CALL "hex_val" [BV.cast 8 (V "c")] ;;
             "d" ::= BV.bor 8 (V "d") (G "ret_hex_val") ;;
             CALL "get_byte" [V "f" + 0, V "f$b", V "f$e"] ;;
             "c" ::= G "ret_get_byte" ;;
             WHEN (V "c" ==? -1) (
               (G "ret_next_entry" ::= 0 ;;
                G "ret_next_entry$b" ::= 0 ;;
                G "ret_next_entry$e" ::= 0) ;;
               RET)) ;;
           ("$a" ::= G "g_ent" + 0 ;;
            "$v" ::= 6 ;;
            ASSERT (V "$v" >=? 0 &&? G "g_ent$b" <=? V "$a" &&? V "$a" + V "$v" <=? G "g_ent$e") ;;
            "q" ::= V "$a" ;;
            "q$b" ::= V "$a" ;;
            "q$e" ::= V "$a" + V "$v") ;;
           ("$v" ::= V "d" ;;
            "$a" ::= V "q" + V "i" ;;
            ASSERT (V "q$b" <=? V "q" + V "i" &&? V "q" + V "i" + 1 <=? V "q$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            SKIP) ;;
           IF (V "c" !=? 58) (
             "brk" ::= 1) (
             (CALL "get_byte" [V "f" + 0, V "f$b", V "f$e"] ;;
              "c" ::= G "ret_get_byte" ;;
              WHEN (V "c" ==? -1) (
                (G "ret_next_entry" ::= 0 ;;
                 G "ret_next_entry$b" ::= 0 ;;
                 G "ret_next_entry$e" ::= 0) ;;
                RET)) ;;
             "i" ::= V "i" + 1))) ;;
        IF (!? (V "c" ==? 32 ||? V "c" ==? 9 ||? V "c" ==? 13 ||? V "c" ==? 10)) (
          CALL "skip_to_eol" [V "f" + 0, V "f$b", V "f$e"] ;;
          "c" ::= G "ret_skip_to_eol" ;;
          WHEN (V "c" ==? -1) (
            (G "ret_next_entry" ::= 0 ;;
             G "ret_next_entry$b" ::= 0 ;;
             G "ret_next_entry$e" ::= 0) ;;
            RET)) (
          CALL "skip_blanks" [V "f" + 0, V "f$b", V "f$e"] ;;
          "c" ::= G "ret_skip_blanks" ;;
          WHEN (V "c" ==? -1) (
            (G "ret_next_entry" ::= 0 ;;
             G "ret_next_entry$b" ::= 0 ;;
             G "ret_next_entry$e" ::= 0) ;;
            RET) ;;
          WHEN (V "c" !=? 10) (
            IF (V "c" ==? 35) (
              CALL "skip_to_eol" [V "f" + 0, V "f$b", V "f$e"] ;;
              "c" ::= G "ret_skip_to_eol" ;;
              WHEN (V "c" ==? -1) (
                (G "ret_next_entry" ::= 0 ;;
                 G "ret_next_entry$b" ::= 0 ;;
                 G "ret_next_entry$e" ::= 0) ;;
                RET)) (
              (("$a" ::= G "g_ent" + 6 ;;
                "$v" ::= 122 ;;
                ASSERT (V "$v" >=? 0 &&? G "g_ent$b" <=? V "$a" &&? V "$a" + V "$v" <=? G "g_ent$e") ;;
                "bp" ::= V "$a" ;;
                "bp$b" ::= V "$a" ;;
                "bp$e" ::= V "$a" + V "$v") ;;
               "room" ::= 121 ;;
               "more" ::= 1 ;;
               WHILE (V "more" ==? 1) (
                 ("$v" ::= V "c" ;;
                  "$a" ::= V "bp" + 0 ;;
                  ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
                  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                  SKIP) ;;
                 ("bp" ::= V "bp" + 1 ;;
                  "bp$b" ::= V "bp$b" ;;
                  "bp$e" ::= V "bp$e") ;;
                 (CALL "get_byte" [V "f" + 0, V "f$b", V "f$e"] ;;
                  "c" ::= G "ret_get_byte" ;;
                  WHEN (V "c" ==? -1) (
                    (G "ret_next_entry" ::= 0 ;;
                     G "ret_next_entry$b" ::= 0 ;;
                     G "ret_next_entry$e" ::= 0) ;;
                    RET)) ;;
                 IF (V "c" ==? 32 ||? V "c" ==? 9 ||? V "c" ==? 13 ||? V "c" ==? 10) (
                   "more" ::= 0) (
                   "room" ::= BV.sub 64 (V "room") 1 ;;
                   IF (V "room" !=? 0) ("more" ::= 1) ("more" ::= 0))) ;;
               "$v" ::= 0 ;;
               "$a" ::= V "bp" + 0 ;;
               ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              WHEN (V "c" !=? 10) (CALL "skip_to_eol" [V "f" + 0, V "f$b", V "f$e"]) ;;
              (G "ret_next_entry" ::= G "g_ent" + 0 ;;
               G "ret_next_entry$b" ::= G "g_ent$b" ;;
               G "ret_next_entry$e" ::= G "g_ent$e") ;;
              RET))))))

def get_byteBody : Cmd :=
  ("$a" ::= V "f" + 8 ;;
   ASSERT (V "f$b" <=? V "f" + 8 &&? V "f" + 8 + 8 <=? V "f$e") ;;
   "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "left" ==? 0) (
    G "ret_get_byte" ::= -1 ;;
    RET) ;;
  ("$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 8 <=? V "f$e") ;;
   "at" ::= A "mem" (V "$a") ;;
   "at$b" ::= A "mbase" (V "$a") ;;
   "at$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "at" + 0 ;;
   ASSERT (V "at$b" <=? V "at" + 0 &&? V "at" + 0 + 1 <=? V "at$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("at" ::= V "at" + 1 ;;
   "at$b" ::= V "at$b" ;;
   "at$e" ::= V "at$e") ;;
  ("$v" ::= V "at" ;;
   "$a" ::= V "f" + 0 ;;
   ASSERT (V "f$b" <=? V "f" + 0 &&? V "f" + 0 + 8 <=? V "f$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "at$b" ;;
   "mend"⟦V "$a"⟧ ::= V "at$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("$v" ::= BV.sub 64 (V "left") 1 ;;
   "$a" ::= V "f" + 8 ;;
   ASSERT (V "f$b" <=? V "f" + 8 &&? V "f" + 8 + 8 <=? V "f$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_get_byte" ::= V "c" ;;
  RET

def skip_blanksBody : Cmd :=
  CALL "get_byte" [V "f" + 0, V "f$b", V "f$e"] ;;
  "c" ::= G "ret_get_byte" ;;
  WHILE (V "c" ==? 32 ||? V "c" ==? 9 ||? V "c" ==? 13) (
    CALL "get_byte" [V "f" + 0, V "f$b", V "f$e"] ;;
    "c" ::= G "ret_get_byte") ;;
  G "ret_skip_blanks" ::= V "c" ;;
  RET

def skip_to_eolBody : Cmd :=
  CALL "get_byte" [V "f" + 0, V "f$b", V "f$e"] ;;
  "c" ::= G "ret_get_byte" ;;
  WHILE (V "c" !=? 10 &&? V "c" !=? -1) (
    CALL "get_byte" [V "f" + 0, V "f$b", V "f$e"] ;;
    "c" ::= G "ret_get_byte") ;;
  G "ret_skip_to_eol" ::= V "c" ;;
  RET

def hex_valBody : Cmd :=
  IF (V "c" >=? 48 &&? V "c" <=? 57) (
    G "ret_hex_val" ::= BV.cast 8 (V "c" - 48) ;;
    RET) (
    IF (V "c" >=? 97 &&? V "c" <=? 102) (
      G "ret_hex_val" ::= BV.cast 8 (V "c" - 97 + 10) ;;
      RET) (
      G "ret_hex_val" ::= BV.cast 8 (V "c" - 65 + 10) ;;
      RET))

def fold_bytesBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? V "k") (
    ("$a" ::= V "s" + V "i" ;;
     ASSERT (V "s$b" <=? V "s" + V "i" &&? V "s" + V "i" + 1 <=? V "s$e") ;;
     "x" ::= A "mem" (V "$a") + 256 * 0) ;;
    "h" ::= BV.add 32 (BV.mul 32 (V "h") 31) (V "x") ;;
    "i" ::= V "i" + 1) ;;
  G "ret_fold_bytes" ::= BV.add 32 (BV.mul 32 (V "h") 31) 1 ;;
  RET

/-- A reader of a text table of hardware identifiers and labels:
`next_entry(f)` reads lines from the stream `f` until one holds an entry
(leading blanks, up to six groups of one or two hexadecimal digits separated
by `:`, a blank, more blanks, then a label up to the next blank or the end of
the line, at most `LABEL_CAP - 1` characters) and returns the entry, or NULL
at the end of the stream. A line that does not start with a digit, or whose
groups are not followed by a blank, or whose label starts with `#`, is
skipped.

* The entry is a global object of `ENT_SIZE` bytes, zeroed at each call: the
 identifier bytes `ENT_HW` (6 bytes, at 0) and the NUL-terminated label
 `ENT_LABEL` (`LABEL_CAP` bytes, at 6).
* The stream is an object of 16 bytes: a pointer to the next byte (8 bytes,
 at 0) and the number of bytes left (64-bit, at 8). `get_byte(f)` returns the
 next byte (0 to 255) and steps the stream, or -1 at its end.
 `skip_blanks(f)` returns the first byte that is not a space, tab or
 carriage return; `skip_to_eol(f)` the first newline or -1.
* Harness: the stream covers the whole input; the reader is called until it
 returns NULL, and each entry's identifier and label are folded into a hash
 (`fold_bytes`: `h = h * 31 + byte`, then `h * 31 + 1`, 32-bit unsigned). -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_next_entry" : GVar), ("ret_next_entry$b" : GVar), ("ret_next_entry$e" : GVar), ("g_ent" : GVar), ("g_ent$b" : GVar), ("g_ent$e" : GVar), ("h_f" : GVar), ("h_f$b" : GVar), ("h_f$e" : GVar), ("h_e" : GVar), ("h_e$b" : GVar), ("h_e$e" : GVar), ("h_p" : GVar), ("h_p$b" : GVar), ("h_p$e" : GVar), ("ret_get_byte" : GVar), ("ret_skip_blanks" : GVar), ("ret_skip_to_eol" : GVar), ("ret_hex_val" : GVar), ("ret_fold_bytes" : GVar), ("h_short" : GVar), ("h_count" : GVar), ("h_hash" : GVar)]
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
    (("next_entry", proc ["f", "f$b", "f$e"] ["c", "i", "d", "brk", "room", "more", "q", "q$b", "q$e", "bp", "bp$b", "bp$e", "$a", "$v"] next_entryBody) : PName × Proc),
    (("get_byte", proc ["f", "f$b", "f$e"] ["left", "c", "at", "at$b", "at$e", "$a", "$v"] get_byteBody) : PName × Proc),
    (("skip_blanks", proc ["f", "f$b", "f$e"] ["c", "$a", "$v"] skip_blanksBody) : PName × Proc),
    (("skip_to_eol", proc ["f", "f$b", "f$e"] ["c", "$a", "$v"] skip_to_eolBody) : PName × Proc),
    (("hex_val", proc ["c"] ["$a", "$v"] hex_valBody) : PName × Proc),
    (("fold_bytes", proc ["h", "s", "s$b", "s$e", "k"] ["i", "x", "$a", "$v"] fold_bytesBody) : PName × Proc)]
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

end LHL.Bench.Memsafe.T682
