/-
  memsafe benchmark `memsafe_666`: program and specification.

  Generated benchmark module (do not edit).  A C library
  function and its test harness, translated with a bounds assertion before
  every memory access; the property is memory safety: no run faults from
  an entry state the precondition admits.  The task is `Holds spec program`
  or its negation.  Imports only `LHL.Core` and `LHL.Notation`;
  well-formedness is checked in `T666Wf.lean`.

  SPDX-License-Identifier: Apache-2.0 AND Zlib
  (this repository's licence and that of the translated C library; its
  notice is in `NOTICE`, its origin in `docs/PROVENANCE.md`)
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Memsafe.T666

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
  ((G "$in" ::= 1 ;;
    G "$in$b" ::= 1 ;;
    G "$in$e" ::= 1 + G "$n" ;;
    G "heap_top" ::= (1 + G "$n" + 16) / 16 * 16 ;;
    G "stk_top" ::= G "mem_cap") ;;
   CALL "malloc" [24] ;;
   (G "h_src" ::= G "ret_malloc" + 0 ;;
    G "h_src$b" ::= G "ret_malloc$b" ;;
    G "h_src$e" ::= G "ret_malloc$e") ;;
   CALL "open_src" [G "h_src" + 0, G "h_src$b", G "h_src$e", G "$in" + 0, G "$in$b", G "$in$e", G "$n"] ;;
   CALL "malloc" [4] ;;
   (G "h_wk" ::= G "ret_malloc" + 0 ;;
    G "h_wk$b" ::= G "ret_malloc$b" ;;
    G "h_wk$e" ::= G "ret_malloc$e") ;;
   CALL "malloc" [4] ;;
   (G "h_tag" ::= G "ret_malloc" + 0 ;;
    G "h_tag$b" ::= G "ret_malloc$b" ;;
    G "h_tag$e" ::= G "ret_malloc$e") ;;
   CALL "malloc" [1] ;;
   (G "h_end" ::= G "ret_malloc" + 0 ;;
    G "h_end$b" ::= G "ret_malloc$b" ;;
    G "h_end$e" ::= G "ret_malloc$e") ;;
   G "h_count" ::= 0 ;;
   G "h_ok" ::= 1 ;;
   G "h_go" ::= 1) ;;
  CALL "calloc" [1, 80] ;;
  (G "h_rec" ::= G "ret_calloc" + 0 ;;
   G "h_rec$b" ::= G "ret_calloc$b" ;;
   G "h_rec$e" ::= G "ret_calloc$e") ;;
  CALL "calloc" [1, 64] ;;
  (G "h_slot" ::= G "ret_calloc" + 0 ;;
   G "h_slot$b" ::= G "ret_calloc$b" ;;
   G "h_slot$e" ::= G "ret_calloc$e") ;;
  WHILE (G "h_go" ==? 1) (
    CALL "read_key" [G "h_src" + 0, G "h_src$b", G "h_src$e", G "h_wk" + 0, G "h_wk$b", G "h_wk$e", G "h_tag" + 0, G "h_tag$b", G "h_tag$e", G "h_end" + 0, G "h_end$b", G "h_end$e"] ;;
    IF (G "ret_read_key" ==? 0) (
      G "h_go" ::= 0) (
      ("$a" ::= G "h_tag" + 0 ;;
       ASSERT (G "h_tag$b" <=? G "h_tag" + 0 &&? G "h_tag" + 0 + 4 <=? G "h_tag$e") ;;
       "tg" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
      CALL "find_slot" [G "h_slot" + 0, G "h_slot$b", G "h_slot$e", G "h_rec" + 0, G "h_rec$b", G "h_rec$e", V "tg"] ;;
      IF (G "ret_find_slot" ==? 0) (
        ("$a" ::= G "h_wk" + 0 ;;
         ASSERT (G "h_wk$b" <=? G "h_wk" + 0 &&? G "h_wk" + 0 + 4 <=? G "h_wk$e") ;;
         G "h_w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        CALL "skip_item" [G "h_src" + 0, G "h_src$b", G "h_src$e", G "h_w"] ;;
        IF (G "ret_skip_item" ==? 0) (
          G "h_ok" ::= 0 ;;
          G "h_go" ::= 0) (
          G "h_count" ::= G "h_count" + 1)) (
        ("$a" ::= G "h_wk" + 0 ;;
         ASSERT (G "h_wk$b" <=? G "h_wk" + 0 &&? G "h_wk" + 0 + 4 <=? G "h_wk$e") ;;
         G "h_w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
        CALL "fill_slot" [G "h_src" + 0, G "h_src$b", G "h_src$e", G "h_slot" + 0, G "h_slot$b", G "h_slot$e", G "h_w"] ;;
        IF (G "ret_fill_slot" ==? 0) (
          G "h_ok" ::= 0 ;;
          G "h_go" ::= 0) (
          G "h_count" ::= G "h_count" + 1))))

def find_slotBody : Cmd :=
  ("c" ::= 0 ;;
   "c$b" ::= 0 ;;
   "c$e" ::= 0) ;;
  IF (V "tg" ==? 1) (
    ("$a" ::= V "rec" + 4 ;;
     "$v" ::= 16 ;;
     ASSERT (V "$v" >=? 0 &&? V "rec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "rec$e") ;;
     "f" ::= V "$a" ;;
     "f$b" ::= V "$a" ;;
     "f$e" ::= V "$a" + V "$v") ;;
    ("c" ::= V "rec" + 0 ;;
     "c$b" ::= V "rec$b" ;;
     "c$e" ::= V "rec$e") ;;
    CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 1, 33, 4, 4, V "f" + 0, V "f$b", V "f$e", V "c" + 0, V "c$b", V "c$e"] ;;
    G "ret_find_slot" ::= 1 ;;
    RET) (
    IF (V "tg" ==? 2) (
      ("f" ::= V "rec" + 21 ;;
       "f$b" ::= V "rec$b" ;;
       "f$e" ::= V "rec$e") ;;
      ("c" ::= V "rec" + 20 ;;
       "c$b" ::= V "rec$b" ;;
       "c$e" ::= V "rec$e") ;;
      CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 2, 18, 1, 1, V "f" + 0, V "f$b", V "f$e", V "c" + 0, V "c$b", V "c$e"] ;;
      G "ret_find_slot" ::= 1 ;;
      RET) (
      IF (V "tg" ==? 3) (
        ("f" ::= V "rec" + 24 ;;
         "f$b" ::= V "rec$b" ;;
         "f$e" ::= V "rec$e") ;;
        CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 3, 3, 8, 1, V "f" + 0, V "f$b", V "f$e", V "c" + 0, V "c$b", V "c$e"] ;;
        G "ret_find_slot" ::= 1 ;;
        RET) (
        IF (V "tg" ==? 4) (
          ("f" ::= V "rec" + 34 ;;
           "f$b" ::= V "rec$b" ;;
           "f$e" ::= V "rec$e") ;;
          ("c" ::= V "rec" + 32 ;;
           "c$b" ::= V "rec$b" ;;
           "c$e" ::= V "rec$e") ;;
          CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 4, 17, 2, 1, V "f" + 0, V "f$b", V "f$e", V "c" + 0, V "c$b", V "c$e"] ;;
          G "ret_find_slot" ::= 1 ;;
          RET) (
          IF (V "tg" ==? 5) (
            ("$a" ::= V "rec" + 40 ;;
             "$v" ::= 8 ;;
             ASSERT (V "$v" >=? 0 &&? V "rec$b" <=? V "$a" &&? V "$a" + V "$v" <=? V "rec$e") ;;
             "f" ::= V "$a" ;;
             "f$b" ::= V "$a" ;;
             "f$e" ::= V "$a" + V "$v") ;;
            ("c" ::= V "rec" + 36 ;;
             "c$b" ::= V "rec$b" ;;
             "c$e" ::= V "rec$e") ;;
            CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 5, 36, 4, 2, V "f" + 0, V "f$b", V "f$e", V "c" + 0, V "c$b", V "c$e"] ;;
            G "ret_find_slot" ::= 1 ;;
            RET) (
            IF (V "tg" ==? 6) (
              ("f" ::= V "rec" + 48 ;;
               "f$b" ::= V "rec$b" ;;
               "f$e" ::= V "rec$e") ;;
              CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 6, 16, 1, 1, V "f" + 0, V "f$b", V "f$e", V "c" + 0, V "c$b", V "c$e"] ;;
              G "ret_find_slot" ::= 1 ;;
              RET) (
              IF (V "tg" ==? 7) (
                ("f" ::= V "rec" + 56 ;;
                 "f$b" ::= V "rec$b" ;;
                 "f$e" ::= V "rec$e") ;;
                CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 7, 21, 8, 1, V "f" + 0, V "f$b", V "f$e", V "c" + 0, V "c$b", V "c$e"] ;;
                G "ret_find_slot" ::= 1 ;;
                RET) (
                IF (V "tg" ==? 8) (
                  ("f" ::= V "rec" + 72 ;;
                   "f$b" ::= V "rec$b" ;;
                   "f$e" ::= V "rec$e") ;;
                  ("c" ::= V "rec" + 64 ;;
                   "c$b" ::= V "rec$b" ;;
                   "c$e" ::= V "rec$e") ;;
                  CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 8, 49, 4, 1, V "f" + 0, V "f$b", V "f$e", V "c" + 0, V "c$b", V "c$e"] ;;
                  G "ret_find_slot" ::= 1 ;;
                  RET) (
                  IF (V "tg" ==? 9) (
                    ("f" ::= V "rec" + 72 ;;
                     "f$b" ::= V "rec$b" ;;
                     "f$e" ::= V "rec$e") ;;
                    ("c" ::= V "rec" + 64 ;;
                     "c$b" ::= V "rec$b" ;;
                     "c$e" ::= V "rec$e") ;;
                    CALL "set_slot" [V "slot" + 0, V "slot$b", V "slot$e", 9, 50, 8, 1, V "f" + 0, V "f$b", V "f$e", V "c" + 0, V "c$b", V "c$e"] ;;
                    G "ret_find_slot" ::= 1 ;;
                    RET) (
                    G "ret_find_slot" ::= 0 ;;
                    RET)))))))))

def take_srcBody : Cmd :=
  ("$a" ::= V "src" + 8 ;;
   ASSERT (V "src$b" <=? V "src" + 8 &&? V "src" + 8 + 8 <=? V "src$e") ;;
   "from" ::= A "mem" (V "$a") ;;
   "from$b" ::= A "mbase" (V "$a") ;;
   "from$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "src" + 8 ;;
   ASSERT (V "src$b" <=? V "src" + 8 &&? V "src" + 8 + 8 <=? V "src$e") ;;
   "t" ::= A "mem" (V "$a") ;;
   "t$b" ::= A "mbase" (V "$a") ;;
   "t$e" ::= A "mend" (V "$a")) ;;
  ("t" ::= V "t" + V "count" ;;
   "t$b" ::= V "t$b" ;;
   "t$e" ::= V "t$e") ;;
  ("$v" ::= V "t" ;;
   "$a" ::= V "src" + 8 ;;
   ASSERT (V "src$b" <=? V "src" + 8 &&? V "src" + 8 + 8 <=? V "src$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "t$b" ;;
   "mend"⟦V "$a"⟧ ::= V "t$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  WHEN (V "buf" !=? 0) (
    CALL "memcpy" [V "buf" + 0, V "buf$b", V "buf$e", V "from" + 0, V "from$b", V "from$e", V "count"]) ;;
  G "ret_take_src" ::= 1 ;;
  RET

def read_nBody : Cmd :=
  WHEN (V "count" ==? 0) (
    G "ret_read_n" ::= 1 ;;
    RET) ;;
  ("$a" ::= V "src" + 16 ;;
   ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
   "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "left" <? V "count") (
    G "ret_read_n" ::= 0 ;;
    RET) ;;
  (CALL "take_src" [V "src" + 0, V "src$b", V "src$e", V "buf" + 0, V "buf$b", V "buf$e", V "count"] ;;
   WHEN (G "ret_take_src" ==? 0) (
     G "ret_read_n" ::= 0 ;;
     RET)) ;;
  ("$a" ::= V "src" + 16 ;;
   ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
   "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  IF (V "left" <? V "count") (
    "$v" ::= 0 ;;
    "$a" ::= V "src" + 16 ;;
    ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) (
    ("$a" ::= V "src" + 16 ;;
     ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
     "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    "$v" ::= BV.sub 64 (V "left") (V "count") ;;
    "$a" ::= V "src" + 16 ;;
    ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
  G "ret_read_n" ::= 1 ;;
  RET

def read_oneBody : Cmd :=
  ("$a" ::= V "src" + 16 ;;
   ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
   "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "left" ==? 0) (
    G "ret_read_one" ::= 0 ;;
    RET) ;;
  ("$a" ::= V "src" + 8 ;;
   ASSERT (V "src$b" <=? V "src" + 8 &&? V "src" + 8 + 8 <=? V "src$e") ;;
   "at" ::= A "mem" (V "$a") ;;
   "at$b" ::= A "mbase" (V "$a") ;;
   "at$e" ::= A "mend" (V "$a")) ;;
  ("$a" ::= V "at" + 0 ;;
   ASSERT (V "at$b" <=? V "at" + 0 &&? V "at" + 0 + 1 <=? V "at$e") ;;
   "c" ::= A "mem" (V "$a") + 256 * 0) ;;
  ("$v" ::= V "c" ;;
   "$a" ::= V "buf" + 0 ;;
   ASSERT (V "buf$b" <=? V "buf" + 0 &&? V "buf" + 0 + 1 <=? V "buf$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$a" ::= V "src" + 8 ;;
   ASSERT (V "src$b" <=? V "src" + 8 &&? V "src" + 8 + 8 <=? V "src$e") ;;
   "at" ::= A "mem" (V "$a") ;;
   "at$b" ::= A "mbase" (V "$a") ;;
   "at$e" ::= A "mend" (V "$a")) ;;
  ("at" ::= V "at" + 1 ;;
   "at$b" ::= V "at$b" ;;
   "at$e" ::= V "at$e") ;;
  ("$v" ::= V "at" ;;
   "$a" ::= V "src" + 8 ;;
   ASSERT (V "src$b" <=? V "src" + 8 &&? V "src" + 8 + 8 <=? V "src$e") ;;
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
  ("$a" ::= V "src" + 16 ;;
   ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
   "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  ("$v" ::= BV.sub 64 (V "left") 1 ;;
   "$a" ::= V "src" + 16 ;;
   ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
   "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
   "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
   "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
   "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
   "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
   SKIP) ;;
  G "ret_read_one" ::= 1 ;;
  RET

def open_srcBody : Cmd :=
  ("none" ::= 0 ;;
   "none$b" ::= 0 ;;
   "none$e" ::= 0) ;;
  ("$v" ::= V "none" ;;
   "$a" ::= V "out" + 0 ;;
   ASSERT (V "out$b" <=? V "out" + 0 &&? V "out" + 0 + 8 <=? V "out$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "none$b" ;;
   "mend"⟦V "$a"⟧ ::= V "none$e" ;;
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
   "$a" ::= V "out" + 8 ;;
   ASSERT (V "out$b" <=? V "out" + 8 &&? V "out" + 8 + 8 <=? V "out$e") ;;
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
  "$v" ::= V "len" ;;
  "$a" ::= V "out" + 16 ;;
  ASSERT (V "out$b" <=? V "out" + 16 &&? V "out" + 16 + 8 <=? V "out$e") ;;
  "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
  "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
  "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
  "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
  "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
  "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
  "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
  "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
  SKIP

def get_v32Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("bp" ::= G "ret_alloca" + 0 ;;
    "bp$b" ::= G "ret_alloca$b" ;;
    "bp$e" ::= G "ret_alloca$e") ;;
   (CALL "read_one" [V "src" + 0, V "src$b", V "src$e", V "bp" + 0, V "bp$b", V "bp$e"] ;;
    WHEN (G "ret_read_one" ==? 0) (
      G "ret_get_v32" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "bp" + 0 ;;
    ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
    "b" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (BV.band 8 (V "b") 128 ==? 0) (
     "result" ::= V "b") (
     "pos" ::= 7 ;;
     "result" ::= BV.band 32 (V "b") 127 ;;
     "go" ::= 1 ;;
     WHILE (V "go" ==? 1) (
       (CALL "read_one" [V "src" + 0, V "src$b", V "src$e", V "bp" + 0, V "bp$b", V "bp$e"] ;;
        WHEN (G "ret_read_one" ==? 0) (
          G "ret_get_v32" ::= 0 ;;
          G "stk_top" ::= V "$sp" ;;
          RET)) ;;
       ("$a" ::= V "bp" + 0 ;;
        ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
        "b" ::= A "mem" (V "$a") + 256 * 0) ;;
       IF (V "pos" >=? 32) (
         IF (V "pos" <? 63) ("sx" ::= 255) ("sx" ::= 1) ;;
         WHEN (V "pos" >=? 64 ||? !? (BV.band 8 (V "b") 127 ==? 0 ||? BV.lshr 32 (V "result") 31 !=? 0 &&? V "b" ==? V "sx")) (
           G "ret_get_v32" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) (
         IF (V "pos" ==? 28) (
           WHEN (BV.band 8 (V "b") 112 !=? 0 &&? BV.band 8 (V "b") 120 !=? 120) (
             G "ret_get_v32" ::= 0 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) ;;
           "result" ::= BV.bor 32 (V "result") (BV.shl 32 (BV.band 32 (V "b") 15) (V "pos"))) (
           "result" ::= BV.bor 32 (V "result") (BV.shl 32 (BV.band 32 (V "b") 127) (V "pos")))) ;;
       "pos" ::= BV.cast 8 (V "pos" + 7) ;;
       WHEN (BV.band 8 (V "b") 128 ==? 0) ("go" ::= 0))) ;;
   ("$v" ::= V "result" ;;
    "$a" ::= V "dest" + 0 ;;
    ASSERT (V "dest$b" <=? V "dest" + 0 &&? V "dest" + 0 + 4 <=? V "dest$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_get_v32" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_v64Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("bp" ::= G "ret_alloca" + 0 ;;
    "bp$b" ::= G "ret_alloca$b" ;;
    "bp$e" ::= G "ret_alloca$e") ;;
   "pos" ::= 0 ;;
   "result" ::= 0 ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     (CALL "read_one" [V "src" + 0, V "src$b", V "src$e", V "bp" + 0, V "bp$b", V "bp$e"] ;;
      WHEN (G "ret_read_one" ==? 0) (
        G "ret_get_v64" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     ("$a" ::= V "bp" + 0 ;;
      ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (V "pos" >=? 63 &&? BV.band 8 (V "b") 254 !=? 0) (
       G "ret_get_v64" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "result" ::= BV.bor 64 (V "result") (BV.shl 64 (BV.band 64 (V "b") 127) (V "pos")) ;;
     "pos" ::= BV.cast 8 (V "pos" + 7) ;;
     WHEN (BV.band 8 (V "b") 128 ==? 0) ("go" ::= 0)) ;;
   ("$v" ::= V "result" ;;
    "$a" ::= V "dest" + 0 ;;
    ASSERT (V "dest$b" <=? V "dest" + 0 &&? V "dest" + 0 + 8 <=? V "dest$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_get_v64" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def skip_vBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [1] ;;
   ("bp" ::= G "ret_alloca" + 0 ;;
    "bp$b" ::= G "ret_alloca$b" ;;
    "bp$e" ::= G "ret_alloca$e") ;;
   "go" ::= 1 ;;
   WHILE (V "go" ==? 1) (
     (CALL "read_n" [V "src" + 0, V "src$b", V "src$e", V "bp" + 0, V "bp$b", V "bp$e", 1] ;;
      WHEN (G "ret_read_n" ==? 0) (
        G "ret_skip_v" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     ("$a" ::= V "bp" + 0 ;;
      ASSERT (V "bp$b" <=? V "bp" + 0 &&? V "bp" + 0 + 1 <=? V "bp$e") ;;
      "b" ::= A "mem" (V "$a") + 256 * 0) ;;
     WHEN (BV.band 8 (V "b") 128 ==? 0) ("go" ::= 0)) ;;
   G "ret_skip_v" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def skip_runBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("lp" ::= G "ret_alloca" + 0 ;;
    "lp$b" ::= G "ret_alloca$b" ;;
    "lp$e" ::= G "ret_alloca$e") ;;
   (CALL "get_v32" [V "src" + 0, V "src$b", V "src$e", V "lp" + 0, V "lp$b", V "lp$e"] ;;
    WHEN (G "ret_get_v32" ==? 0) (
      G "ret_skip_run" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "lp" + 0 ;;
    ASSERT (V "lp$b" <=? V "lp" + 0 &&? V "lp" + 0 + 4 <=? V "lp$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("none" ::= 0 ;;
    "none$b" ::= 0 ;;
    "none$e" ::= 0) ;;
   CALL "read_n" [V "src" + 0, V "src$b", V "src$e", V "none" + 0, V "none$b", V "none$e", V "n"] ;;
   G "ret_skip_run" ::= G "ret_read_n" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def read_keyBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("tp" ::= G "ret_alloca" + 0 ;;
    "tp$b" ::= G "ret_alloca$b" ;;
    "tp$e" ::= G "ret_alloca$e") ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "at_end" + 0 ;;
    ASSERT (V "at_end$b" <=? V "at_end" + 0 &&? V "at_end" + 0 + 1 <=? V "at_end$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "wk" + 0 ;;
    ASSERT (V "wk$b" <=? V "wk" + 0 &&? V "wk" + 0 + 4 <=? V "wk$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "tag" + 0 ;;
    ASSERT (V "tag$b" <=? V "tag" + 0 &&? V "tag" + 0 + 4 <=? V "tag$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$a" ::= V "src" + 16 ;;
    ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
    "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "left" ==? 0) (
     ("$v" ::= 1 ;;
      "$a" ::= V "at_end" + 0 ;;
      ASSERT (V "at_end$b" <=? V "at_end" + 0 &&? V "at_end" + 0 + 1 <=? V "at_end$e") ;;
      "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
      SKIP) ;;
     G "ret_read_key" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   (CALL "get_v32" [V "src" + 0, V "src$b", V "src$e", V "tp" + 0, V "tp$b", V "tp$e"] ;;
    WHEN (G "ret_get_v32" ==? 0) (
      G "ret_read_key" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "tp" + 0 ;;
    ASSERT (V "tp$b" <=? V "tp" + 0 &&? V "tp" + 0 + 4 <=? V "tp$e") ;;
    "k" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$v" ::= BV.lshr 32 (V "k") 3 ;;
    "$a" ::= V "tag" + 0 ;;
    ASSERT (V "tag$b" <=? V "tag" + 0 &&? V "tag" + 0 + 4 <=? V "tag$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   ("$v" ::= BV.band 32 (V "k") 7 ;;
    "$a" ::= V "wk" + 0 ;;
    ASSERT (V "wk$b" <=? V "wk" + 0 &&? V "wk" + 0 + 4 <=? V "wk$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_read_key" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def skip_itemBody : Cmd :=
  ("none" ::= 0 ;;
   "none$b" ::= 0 ;;
   "none$e" ::= 0) ;;
  IF (V "wk" ==? 0) (
    CALL "skip_v" [V "src" + 0, V "src$b", V "src$e"] ;;
    G "ret_skip_item" ::= G "ret_skip_v" ;;
    RET) (
    IF (V "wk" ==? 1) (
      CALL "read_n" [V "src" + 0, V "src$b", V "src$e", V "none" + 0, V "none$b", V "none$e", 8] ;;
      G "ret_skip_item" ::= G "ret_read_n" ;;
      RET) (
      IF (V "wk" ==? 2) (
        CALL "skip_run" [V "src" + 0, V "src$b", V "src$e"] ;;
        G "ret_skip_item" ::= G "ret_skip_run" ;;
        RET) (
        IF (V "wk" ==? 5) (
          CALL "read_n" [V "src" + 0, V "src$b", V "src$e", V "none" + 0, V "none$b", V "none$e", 4] ;;
          G "ret_skip_item" ::= G "ret_read_n" ;;
          RET) (
          G "ret_skip_item" ::= 0 ;;
          RET))))

def get_z64Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("vp" ::= G "ret_alloca" + 0 ;;
    "vp$b" ::= G "ret_alloca$b" ;;
    "vp$e" ::= G "ret_alloca$e") ;;
   (CALL "get_v64" [V "src" + 0, V "src$b", V "src$e", V "vp" + 0, V "vp$b", V "vp$e"] ;;
    WHEN (G "ret_get_v64" ==? 0) (
      G "ret_get_z64" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "vp" + 0 ;;
    ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
    "value" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   IF (BV.band 64 (V "value") 1 !=? 0) (
     "$v" ::= BV.compl 64 (BV.lshr 64 (V "value") 1) ;;
     "$a" ::= V "dest" + 0 ;;
     ASSERT (V "dest$b" <=? V "dest" + 0 &&? V "dest" + 0 + 8 <=? V "dest$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) (
     "$v" ::= BV.lshr 64 (V "value") 1 ;;
     "$a" ::= V "dest" + 0 ;;
     ASSERT (V "dest$b" <=? V "dest" + 0 &&? V "dest" + 0 + 8 <=? V "dest$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
     "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
     "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
     "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
     "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
     "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
     "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
     SKIP) ;;
   G "ret_get_z64" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_f32Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("u" ::= G "ret_alloca" + 0 ;;
    "u$b" ::= G "ret_alloca$b" ;;
    "u$e" ::= G "ret_alloca$e") ;;
   (CALL "read_n" [V "src" + 0, V "src$b", V "src$e", V "u" + 0, V "u$b", V "u$e", 4] ;;
    WHEN (G "ret_read_n" ==? 0) (
      G "ret_get_f32" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "u" + 0 ;;
    ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 4 <=? V "u$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "dest" + 0 ;;
    ASSERT (V "dest$b" <=? V "dest" + 0 &&? V "dest" + 0 + 4 <=? V "dest$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    SKIP) ;;
   G "ret_get_f32" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def get_f64Body : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [8] ;;
   ("u" ::= G "ret_alloca" + 0 ;;
    "u$b" ::= G "ret_alloca$b" ;;
    "u$e" ::= G "ret_alloca$e") ;;
   (CALL "read_n" [V "src" + 0, V "src$b", V "src$e", V "u" + 0, V "u$b", V "u$e", 8] ;;
    WHEN (G "ret_read_n" ==? 0) (
      G "ret_get_f64" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "u" + 0 ;;
    ASSERT (V "u$b" <=? V "u" + 0 &&? V "u" + 0 + 8 <=? V "u$e") ;;
    "x" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$v" ::= V "x" ;;
    "$a" ::= V "dest" + 0 ;;
    ASSERT (V "dest$b" <=? V "dest" + 0 &&? V "dest" + 0 + 8 <=? V "dest$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_get_f64" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def open_partBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   (CALL "get_v32" [V "src" + 0, V "src$b", V "src$e", V "np" + 0, V "np$b", V "np$e"] ;;
    WHEN (G "ret_get_v32" ==? 0) (
      G "ret_open_part" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   CALL "memcpy" [V "part" + 0, V "part$b", V "part$e", V "src" + 0, V "src$b", V "src$e", 24] ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 4 <=? V "np$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   ("$a" ::= V "part" + 16 ;;
    ASSERT (V "part$b" <=? V "part" + 16 &&? V "part" + 16 + 8 <=? V "part$e") ;;
    "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   WHEN (V "left" <? V "n") (
     G "ret_open_part" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$v" ::= V "n" ;;
    "$a" ::= V "part" + 16 ;;
    ASSERT (V "part$b" <=? V "part" + 16 &&? V "part" + 16 + 8 <=? V "part$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   ("$a" ::= V "src" + 16 ;;
    ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
    "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
   ("$v" ::= BV.sub 64 (V "left") (V "n") ;;
    "$a" ::= V "src" + 16 ;;
    ASSERT (V "src$b" <=? V "src" + 16 &&? V "src" + 16 + 8 <=? V "src$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
    "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
    "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
    "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
    "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
    "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
    SKIP) ;;
   G "ret_open_part" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def end_partBody : Cmd :=
  ("$a" ::= V "part" + 16 ;;
   ASSERT (V "part$b" <=? V "part" + 16 &&? V "part" + 16 + 8 <=? V "part$e") ;;
   "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
  WHEN (V "left" !=? 0) (
    ("none" ::= 0 ;;
     "none$b" ::= 0 ;;
     "none$e" ::= 0) ;;
    ("$a" ::= V "part" + 16 ;;
     ASSERT (V "part$b" <=? V "part" + 16 &&? V "part" + 16 + 8 <=? V "part$e") ;;
     "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
    CALL "read_n" [V "part" + 0, V "part$b", V "part$e", V "none" + 0, V "none$b", V "none$e", V "left"] ;;
    WHEN (G "ret_read_n" ==? 0) (
      G "ret_end_part" ::= 0 ;;
      RET)) ;;
  ("$a" ::= V "part" + 8 ;;
   ASSERT (V "part$b" <=? V "part" + 8 &&? V "part" + 8 + 8 <=? V "part$e") ;;
   "at" ::= A "mem" (V "$a") ;;
   "at$b" ::= A "mbase" (V "$a") ;;
   "at$e" ::= A "mend" (V "$a")) ;;
  ("$v" ::= V "at" ;;
   "$a" ::= V "src" + 8 ;;
   ASSERT (V "src$b" <=? V "src" + 8 &&? V "src" + 8 + 8 <=? V "src$e") ;;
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
  G "ret_end_part" ::= 1 ;;
  RET

def get_flagBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("vp" ::= G "ret_alloca" + 0 ;;
    "vp$b" ::= G "ret_alloca$b" ;;
    "vp$e" ::= G "ret_alloca$e") ;;
   (CALL "get_v32" [V "src" + 0, V "src$b", V "src$e", V "vp" + 0, V "vp$b", V "vp$e"] ;;
    WHEN (G "ret_get_v32" ==? 0) (
      G "ret_get_flag" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "vp" + 0 ;;
    ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 4 <=? V "vp$e") ;;
    "value" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   IF (V "value" !=? 0) (
     "$v" ::= 1 ;;
     "$a" ::= V "dest" + 0 ;;
     ASSERT (V "dest$b" <=? V "dest" + 0 &&? V "dest" + 0 + 1 <=? V "dest$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) (
     "$v" ::= 0 ;;
     "$a" ::= V "dest" + 0 ;;
     ASSERT (V "dest$b" <=? V "dest" + 0 &&? V "dest" + 0 + 1 <=? V "dest$e") ;;
     "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
     SKIP) ;;
   G "ret_get_flag" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def put_flagBody : Cmd :=
  ("$a" ::= V "slot" + 40 ;;
   ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
   "d" ::= A "mem" (V "$a") ;;
   "d$b" ::= A "mbase" (V "$a") ;;
   "d$e" ::= A "mend" (V "$a")) ;;
  CALL "get_flag" [V "src" + 0, V "src$b", V "src$e", V "d" + 0, V "d$b", V "d$e"] ;;
  G "ret_put_flag" ::= G "ret_get_flag" ;;
  RET

def put_intBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("$a" ::= V "slot" + 30 ;;
    ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
    "kind" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (BV.band 8 (V "kind") 15 ==? 2) (
     CALL "alloca" [8] ;;
     ("vp" ::= G "ret_alloca" + 0 ;;
      "vp$b" ::= G "ret_alloca$b" ;;
      "vp$e" ::= G "ret_alloca$e") ;;
     (CALL "get_v64" [V "src" + 0, V "src$b", V "src$e", V "vp" + 0, V "vp$b", V "vp$e"] ;;
      WHEN (G "ret_get_v64" ==? 0) (
        G "ret_put_int" ::= 0 ;;
        G "stk_top" ::= V "$sp" ;;
        RET)) ;;
     ("$a" ::= V "vp" + 0 ;;
      ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
      "value" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
     (("$a" ::= V "slot" + 26 ;;
       ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
       "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (V "w" ==? 8) (
        ("$a" ::= V "slot" + 40 ;;
         ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
         "d" ::= A "mem" (V "$a") ;;
         "d$b" ::= A "mbase" (V "$a") ;;
         "d$e" ::= A "mend" (V "$a")) ;;
        ("$v" ::= V "value" ;;
         "$a" ::= V "d" + 0 ;;
         ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        "fitted" ::= V "value") (
        ("$a" ::= V "slot" + 26 ;;
         ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        IF (V "w" ==? 4) (
          ("$a" ::= V "slot" + 40 ;;
           ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
           "d" ::= A "mem" (V "$a") ;;
           "d$b" ::= A "mbase" (V "$a") ;;
           "d$e" ::= A "mend" (V "$a")) ;;
          ("$v" ::= V "value" ;;
           "$a" ::= V "d" + 0 ;;
           ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 4 <=? V "d$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          "fitted" ::= BV.cast 32 (V "value") ;;
          SKIP) (
          ("$a" ::= V "slot" + 26 ;;
           ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          IF (V "w" ==? 2) (
            ("$a" ::= V "slot" + 40 ;;
             ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
             "d" ::= A "mem" (V "$a") ;;
             "d$b" ::= A "mbase" (V "$a") ;;
             "d$e" ::= A "mend" (V "$a")) ;;
            ("$v" ::= V "value" ;;
             "$a" ::= V "d" + 0 ;;
             ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 2 <=? V "d$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             SKIP) ;;
            "fitted" ::= BV.cast 16 (V "value") ;;
            SKIP) (
            ("$a" ::= V "slot" + 26 ;;
             ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
             "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            IF (V "w" ==? 1) (
              ("$a" ::= V "slot" + 40 ;;
               ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
               "d" ::= A "mem" (V "$a") ;;
               "d$b" ::= A "mbase" (V "$a") ;;
               "d$e" ::= A "mend" (V "$a")) ;;
              ("$v" ::= V "value" ;;
               "$a" ::= V "d" + 0 ;;
               ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "fitted" ::= BV.cast 8 (V "value") ;;
              SKIP) (
              G "ret_put_int" ::= 0 ;;
              G "stk_top" ::= V "$sp" ;;
              RET))))) ;;
     WHEN (V "fitted" !=? V "value") (
       G "ret_put_int" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     G "ret_put_int" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     CALL "alloca" [8] ;;
     ("vp" ::= G "ret_alloca" + 0 ;;
      "vp$b" ::= G "ret_alloca$b" ;;
      "vp$e" ::= G "ret_alloca$e") ;;
     CALL "alloca" [8] ;;
     ("sp" ::= G "ret_alloca" + 0 ;;
      "sp$b" ::= G "ret_alloca$b" ;;
      "sp$e" ::= G "ret_alloca$e") ;;
     ("$a" ::= V "slot" + 30 ;;
      ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
      "kind" ::= A "mem" (V "$a") + 256 * 0) ;;
     IF (BV.band 8 (V "kind") 15 ==? 3) (
       (CALL "get_z64" [V "src" + 0, V "src$b", V "src$e", V "sp" + 0, V "sp$b", V "sp$e"] ;;
        WHEN (G "ret_get_z64" ==? 0) (
          G "ret_put_int" ::= 0 ;;
          G "stk_top" ::= V "$sp" ;;
          RET)) ;;
       ("$a" ::= V "sp" + 0 ;;
        ASSERT (V "sp$b" <=? V "sp" + 0 &&? V "sp" + 0 + 8 <=? V "sp$e") ;;
        "sv" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       WHEN (V "sv" >=? 9223372036854775808) ("sv" ::= V "sv" - 18446744073709551616)) (
       (CALL "get_v64" [V "src" + 0, V "src$b", V "src$e", V "vp" + 0, V "vp$b", V "vp$e"] ;;
        WHEN (G "ret_get_v64" ==? 0) (
          G "ret_put_int" ::= 0 ;;
          G "stk_top" ::= V "$sp" ;;
          RET)) ;;
       ("$a" ::= V "vp" + 0 ;;
        ASSERT (V "vp$b" <=? V "vp" + 0 &&? V "vp" + 0 + 8 <=? V "vp$e") ;;
        "value" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
       ("$a" ::= V "slot" + 26 ;;
        ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
        "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
       IF (V "w" ==? 8) (
         "sv" ::= V "value" ;;
         WHEN (V "sv" >=? 9223372036854775808) ("sv" ::= V "sv" - 18446744073709551616)) (
         "sv" ::= BV.cast 32 (V "value") ;;
         WHEN (V "sv" >=? 2147483648) ("sv" ::= V "sv" - 4294967296))) ;;
     (("$a" ::= V "slot" + 26 ;;
       ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
       "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
      IF (V "w" ==? 8) (
        ("$a" ::= V "slot" + 40 ;;
         ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
         "d" ::= A "mem" (V "$a") ;;
         "d$b" ::= A "mbase" (V "$a") ;;
         "d$e" ::= A "mend" (V "$a")) ;;
        ("$v" ::= V "sv" ;;
         "$a" ::= V "d" + 0 ;;
         ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 8 <=? V "d$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
         "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
         "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
         "mem"⟦V "$a" + 4⟧ ::= BV.cast 8 (V "$v" / 4294967296) ;;
         "mem"⟦V "$a" + 5⟧ ::= BV.cast 8 (V "$v" / 1099511627776) ;;
         "mem"⟦V "$a" + 6⟧ ::= BV.cast 8 (V "$v" / 281474976710656) ;;
         "mem"⟦V "$a" + 7⟧ ::= BV.cast 8 (V "$v" / 72057594037927936) ;;
         SKIP) ;;
        "fitted" ::= V "sv") (
        ("$a" ::= V "slot" + 26 ;;
         ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
         "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
        IF (V "w" ==? 4) (
          ("$a" ::= V "slot" + 40 ;;
           ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
           "d" ::= A "mem" (V "$a") ;;
           "d$b" ::= A "mbase" (V "$a") ;;
           "d$e" ::= A "mend" (V "$a")) ;;
          ("$v" ::= V "sv" ;;
           "$a" ::= V "d" + 0 ;;
           ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 4 <=? V "d$e") ;;
           "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
           "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
           "mem"⟦V "$a" + 2⟧ ::= BV.cast 8 (V "$v" / 65536) ;;
           "mem"⟦V "$a" + 3⟧ ::= BV.cast 8 (V "$v" / 16777216) ;;
           SKIP) ;;
          "fitted" ::= BV.cast 32 (V "sv") ;;
          WHEN (V "fitted" >=? 2147483648) ("fitted" ::= V "fitted" - 4294967296)) (
          ("$a" ::= V "slot" + 26 ;;
           ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
           "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
          IF (V "w" ==? 2) (
            ("$a" ::= V "slot" + 40 ;;
             ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
             "d" ::= A "mem" (V "$a") ;;
             "d$b" ::= A "mbase" (V "$a") ;;
             "d$e" ::= A "mend" (V "$a")) ;;
            ("$v" ::= V "sv" ;;
             "$a" ::= V "d" + 0 ;;
             ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 2 <=? V "d$e") ;;
             "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
             "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
             SKIP) ;;
            "fitted" ::= BV.cast 16 (V "sv") ;;
            WHEN (V "fitted" >=? 32768) ("fitted" ::= V "fitted" - 65536)) (
            ("$a" ::= V "slot" + 26 ;;
             ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
             "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            IF (V "w" ==? 1) (
              ("$a" ::= V "slot" + 40 ;;
               ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
               "d" ::= A "mem" (V "$a") ;;
               "d$b" ::= A "mbase" (V "$a") ;;
               "d$e" ::= A "mend" (V "$a")) ;;
              ("$v" ::= V "sv" ;;
               "$a" ::= V "d" + 0 ;;
               ASSERT (V "d$b" <=? V "d" + 0 &&? V "d" + 0 + 1 <=? V "d$e") ;;
               "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
               SKIP) ;;
              "fitted" ::= BV.cast 8 (V "sv") ;;
              WHEN (V "fitted" >=? 128) ("fitted" ::= V "fitted" - 256)) (
              G "ret_put_int" ::= 0 ;;
              G "stk_top" ::= V "$sp" ;;
              RET))))) ;;
     WHEN (V "fitted" !=? V "sv") (
       G "ret_put_int" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     G "ret_put_int" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET)) ;;
  G "stk_top" ::= V "$sp"

def put_blobBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   (CALL "get_v32" [V "src" + 0, V "src$b", V "src$e", V "np" + 0, V "np$b", V "np$e"] ;;
    WHEN (G "ret_get_v32" ==? 0) (
      G "ret_put_blob" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 4 <=? V "np$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "n" >? 65535) (
     G "ret_put_blob" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   IF (V "n" + 2 <? 4) ("need" ::= 4) ("need" ::= V "n" + 2) ;;
   WHEN (V "need" <? V "n") (
     G "ret_put_blob" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "slot" + 30 ;;
    ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
    "kind" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (BV.band 8 (V "kind") 192 ==? 128) (
     G "ret_put_blob" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     ("$a" ::= V "slot" + 26 ;;
      ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
      "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     WHEN (V "w" <? V "need") (
       G "ret_put_blob" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET) ;;
     "$a" ::= V "slot" + 40 ;;
     ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
     "dest" ::= A "mem" (V "$a") ;;
     "dest$b" ::= A "mbase" (V "$a") ;;
     "dest$e" ::= A "mend" (V "$a")) ;;
   ("$v" ::= V "n" ;;
    "$a" ::= V "dest" + 0 ;;
    ASSERT (V "dest$b" <=? V "dest" + 0 &&? V "dest" + 0 + 2 <=? V "dest$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
    SKIP) ;;
   ("body" ::= V "dest" + 2 ;;
    "body$b" ::= V "dest$b" ;;
    "body$e" ::= V "dest$e") ;;
   CALL "read_n" [V "src" + 0, V "src$b", V "src$e", V "body" + 0, V "body$b", V "body$e", V "n"] ;;
   G "ret_put_blob" ::= G "ret_read_n" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def put_textBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   ("$a" ::= V "slot" + 40 ;;
    ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
    "dest" ::= A "mem" (V "$a") ;;
    "dest$b" ::= A "mbase" (V "$a") ;;
    "dest$e" ::= A "mend" (V "$a")) ;;
   (CALL "get_v32" [V "src" + 0, V "src$b", V "src$e", V "np" + 0, V "np$b", V "np$e"] ;;
    WHEN (G "ret_get_v32" ==? 0) (
      G "ret_put_text" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 4 <=? V "np$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "n" ==? 4294967295) (
     G "ret_put_text" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   "need" ::= BV.add 32 (V "n") 1 ;;
   WHEN (V "need" <? V "n") (
     G "ret_put_text" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "slot" + 30 ;;
    ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
    "kind" ::= A "mem" (V "$a") + 256 * 0) ;;
   IF (BV.band 8 (V "kind") 192 ==? 128) (
     G "ret_put_text" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     ("$a" ::= V "slot" + 26 ;;
      ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
      "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     WHEN (V "w" <? V "need") (
       G "ret_put_text" ::= 0 ;;
       G "stk_top" ::= V "$sp" ;;
       RET)) ;;
   ("$v" ::= 0 ;;
    "$a" ::= V "dest" + V "n" ;;
    ASSERT (V "dest$b" <=? V "dest" + V "n" &&? V "dest" + V "n" + 1 <=? V "dest$e") ;;
    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
    SKIP) ;;
   (CALL "read_n" [V "src" + 0, V "src$b", V "src$e", V "dest" + 0, V "dest$b", V "dest$e", V "n"] ;;
    WHEN (G "ret_read_n" ==? 0) (
      G "ret_put_text" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   G "ret_put_text" ::= 1 ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def put_exactBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (CALL "alloca" [4] ;;
   ("np" ::= G "ret_alloca" + 0 ;;
    "np$b" ::= G "ret_alloca$b" ;;
    "np$e" ::= G "ret_alloca$e") ;;
   (CALL "get_v32" [V "src" + 0, V "src$b", V "src$e", V "np" + 0, V "np$b", V "np$e"] ;;
    WHEN (G "ret_get_v32" ==? 0) (
      G "ret_put_exact" ::= 0 ;;
      G "stk_top" ::= V "$sp" ;;
      RET)) ;;
   ("$a" ::= V "np" + 0 ;;
    ASSERT (V "np$b" <=? V "np" + 0 &&? V "np" + 0 + 4 <=? V "np$e") ;;
    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * 0)))) ;;
   WHEN (V "n" >? 65535) (
     G "ret_put_exact" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   WHEN (V "n" ==? 0) (
     ("$a" ::= V "slot" + 40 ;;
      ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
      "d" ::= A "mem" (V "$a") ;;
      "d$b" ::= A "mbase" (V "$a") ;;
      "d$e" ::= A "mend" (V "$a")) ;;
     ("$a" ::= V "slot" + 26 ;;
      ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
      "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
     CALL "memset" [V "d" + 0, V "d$b", V "d$e", 0, V "w"] ;;
     G "ret_put_exact" ::= 1 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "slot" + 26 ;;
    ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
    "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   WHEN (V "n" !=? V "w") (
     G "ret_put_exact" ::= 0 ;;
     G "stk_top" ::= V "$sp" ;;
     RET) ;;
   ("$a" ::= V "slot" + 40 ;;
    ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
    "d" ::= A "mem" (V "$a") ;;
    "d$b" ::= A "mbase" (V "$a") ;;
    "d$e" ::= A "mend" (V "$a")) ;;
   ("$a" ::= V "slot" + 26 ;;
    ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
    "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
   CALL "read_n" [V "src" + 0, V "src$b", V "src$e", V "d" + 0, V "d$b", V "d$e", V "w"] ;;
   G "ret_put_exact" ::= G "ret_read_n" ;;
   G "stk_top" ::= V "$sp" ;;
   RET) ;;
  G "stk_top" ::= V "$sp"

def fill_plainBody : Cmd :=
  ("$a" ::= V "slot" + 30 ;;
   ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
   "kind" ::= A "mem" (V "$a") + 256 * 0) ;;
  "k" ::= BV.band 8 (V "kind") 15 ;;
  IF (V "k" ==? 0) (
    WHEN (!? (V "wk" ==? 0 ||? V "wk" ==? 255)) (
      G "ret_fill_plain" ::= 0 ;;
      RET) ;;
    CALL "put_flag" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e"] ;;
    G "ret_fill_plain" ::= G "ret_put_flag" ;;
    RET) (
    IF (V "k" ==? 1 ||? V "k" ==? 2 ||? V "k" ==? 3) (
      WHEN (!? (V "wk" ==? 0 ||? V "wk" ==? 255)) (
        G "ret_fill_plain" ::= 0 ;;
        RET) ;;
      CALL "put_int" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e"] ;;
      G "ret_fill_plain" ::= G "ret_put_int" ;;
      RET) (
      IF (V "k" ==? 4) (
        WHEN (!? (V "wk" ==? 5 ||? V "wk" ==? 255)) (
          G "ret_fill_plain" ::= 0 ;;
          RET) ;;
        ("$a" ::= V "slot" + 40 ;;
         ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
         "d" ::= A "mem" (V "$a") ;;
         "d$b" ::= A "mbase" (V "$a") ;;
         "d$e" ::= A "mend" (V "$a")) ;;
        CALL "get_f32" [V "src" + 0, V "src$b", V "src$e", V "d" + 0, V "d$b", V "d$e"] ;;
        G "ret_fill_plain" ::= G "ret_get_f32" ;;
        RET) (
        IF (V "k" ==? 5) (
          WHEN (!? (V "wk" ==? 1 ||? V "wk" ==? 255)) (
            G "ret_fill_plain" ::= 0 ;;
            RET) ;;
          ("$a" ::= V "slot" + 40 ;;
           ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
           "d" ::= A "mem" (V "$a") ;;
           "d$b" ::= A "mbase" (V "$a") ;;
           "d$e" ::= A "mend" (V "$a")) ;;
          CALL "get_f64" [V "src" + 0, V "src$b", V "src$e", V "d" + 0, V "d$b", V "d$e"] ;;
          G "ret_fill_plain" ::= G "ret_get_f64" ;;
          RET) (
          IF (V "k" ==? 6) (
            WHEN (V "wk" !=? 2) (
              G "ret_fill_plain" ::= 0 ;;
              RET) ;;
            CALL "put_blob" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e"] ;;
            G "ret_fill_plain" ::= G "ret_put_blob" ;;
            RET) (
            IF (V "k" ==? 7) (
              WHEN (V "wk" !=? 2) (
                G "ret_fill_plain" ::= 0 ;;
                RET) ;;
              CALL "put_text" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e"] ;;
              G "ret_fill_plain" ::= G "ret_put_text" ;;
              RET) (
              IF (V "k" ==? 8 ||? V "k" ==? 9) (
                WHEN (V "wk" !=? 2) (
                  G "ret_fill_plain" ::= 0 ;;
                  RET) ;;
                STOP) (
                IF (V "k" ==? 11) (
                  WHEN (V "wk" !=? 2) (
                    G "ret_fill_plain" ::= 0 ;;
                    RET) ;;
                  CALL "put_exact" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e"] ;;
                  G "ret_fill_plain" ::= G "ret_put_exact" ;;
                  RET) (
                  G "ret_fill_plain" ::= 0 ;;
                  RET))))))))

def fill_inlineBody : Cmd :=
  "$sp" ::= G "stk_top" ;;
  (("$a" ::= V "slot" + 30 ;;
    ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
    "kind" ::= A "mem" (V "$a") + 256 * 0) ;;
   "rep" ::= BV.band 8 (V "kind") 48 ;;
   IF (V "rep" ==? 0) (
     CALL "fill_plain" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e", V "wk"] ;;
     G "ret_fill_inline" ::= G "ret_fill_plain" ;;
     G "stk_top" ::= V "$sp" ;;
     RET) (
     IF (V "rep" ==? 16) (
       ("$a" ::= V "slot" + 48 ;;
        ASSERT (V "slot$b" <=? V "slot" + 48 &&? V "slot" + 48 + 8 <=? V "slot$e") ;;
        "count" ::= A "mem" (V "$a") ;;
        "count$b" ::= A "mbase" (V "$a") ;;
        "count$e" ::= A "mend" (V "$a")) ;;
       WHEN (V "count" !=? 0) (
         ("$a" ::= V "slot" + 48 ;;
          ASSERT (V "slot$b" <=? V "slot" + 48 &&? V "slot" + 48 + 8 <=? V "slot$e") ;;
          "count" ::= A "mem" (V "$a") ;;
          "count$b" ::= A "mbase" (V "$a") ;;
          "count$e" ::= A "mend" (V "$a")) ;;
         "$v" ::= 1 ;;
         "$a" ::= V "count" + 0 ;;
         ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 1 <=? V "count$e") ;;
         "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
         SKIP) ;;
       CALL "fill_plain" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e", V "wk"] ;;
       G "ret_fill_inline" ::= G "ret_fill_plain" ;;
       G "stk_top" ::= V "$sp" ;;
       RET) (
       IF (V "rep" ==? 32) (
         IF (V "wk" ==? 2) (
           ("$a" ::= V "slot" + 30 ;;
            ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
            "kind" ::= A "mem" (V "$a") + 256 * 0) ;;
           IF (BV.band 8 (V "kind") 15 <=? 5) (
             "status" ::= 1 ;;
             CALL "alloca" [24] ;;
             ("part" ::= G "ret_alloca" + 0 ;;
              "part$b" ::= G "ret_alloca$b" ;;
              "part$e" ::= G "ret_alloca$e") ;;
             (("$a" ::= V "slot" + 48 ;;
               ASSERT (V "slot$b" <=? V "slot" + 48 &&? V "slot" + 48 + 8 <=? V "slot$e") ;;
               "count" ::= A "mem" (V "$a") ;;
               "count$b" ::= A "mbase" (V "$a") ;;
               "count$e" ::= A "mend" (V "$a")) ;;
              ("$a" ::= V "slot" + 32 ;;
               ASSERT (V "slot$b" <=? V "slot" + 32 &&? V "slot" + 32 + 8 <=? V "slot$e") ;;
               "at" ::= A "mem" (V "$a") ;;
               "at$b" ::= A "mbase" (V "$a") ;;
               "at$e" ::= A "mend" (V "$a")) ;;
              ("$a" ::= V "slot" + 26 ;;
               ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
               "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              ("$a" ::= V "count" + 0 ;;
               ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
               "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              ("cur" ::= V "at" + V "w" * V "n" ;;
               "cur$b" ::= V "at$b" ;;
               "cur$e" ::= V "at$e") ;;
              "$v" ::= V "cur" ;;
              "$a" ::= V "slot" + 40 ;;
              ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
              "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
              "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
              "mem"⟦V "$a"⟧ ::= V "$v" ;;
              "mem"⟦V "$a" + 1⟧ ::= 0 ;;
              "mem"⟦V "$a" + 2⟧ ::= 0 ;;
              "mem"⟦V "$a" + 3⟧ ::= 0 ;;
              "mem"⟦V "$a" + 4⟧ ::= 0 ;;
              "mem"⟦V "$a" + 5⟧ ::= 0 ;;
              "mem"⟦V "$a" + 6⟧ ::= 0 ;;
              "mem"⟦V "$a" + 7⟧ ::= 0 ;;
              SKIP) ;;
             (CALL "open_part" [V "src" + 0, V "src$b", V "src$e", V "part" + 0, V "part$b", V "part$e"] ;;
              WHEN (G "ret_open_part" ==? 0) (
                G "ret_fill_inline" ::= 0 ;;
                G "stk_top" ::= V "$sp" ;;
                RET)) ;;
             "go" ::= 1 ;;
             WHILE (V "go" ==? 1) (
               (("$a" ::= V "part" + 16 ;;
                 ASSERT (V "part$b" <=? V "part" + 16 &&? V "part" + 16 + 8 <=? V "part$e") ;;
                 "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
                IF (V "left" >? 0) (
                  ("$a" ::= V "count" + 0 ;;
                   ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
                   "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                  ("$a" ::= V "slot" + 28 ;;
                   ASSERT (V "slot$b" <=? V "slot" + 28 &&? V "slot" + 28 + 2 <=? V "slot$e") ;;
                   "cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                  IF (V "n" <? V "cap") ("c" ::= 1) ("c" ::= 0)) (
                  "c" ::= 0)) ;;
               IF (V "c" ==? 1) (
                 CALL "fill_plain" [V "part" + 0, V "part$b", V "part$e", V "slot" + 0, V "slot$b", V "slot$e", 255] ;;
                 IF (G "ret_fill_plain" ==? 0) (
                   "status" ::= 0 ;;
                   "go" ::= 0) (
                   ("$a" ::= V "count" + 0 ;;
                    ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
                    "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                   ("$v" ::= BV.add 16 (V "n") 1 ;;
                    "$a" ::= V "count" + 0 ;;
                    ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
                    "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
                    "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
                    SKIP) ;;
                   ("$a" ::= V "slot" + 40 ;;
                    ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
                    "cur" ::= A "mem" (V "$a") ;;
                    "cur$b" ::= A "mbase" (V "$a") ;;
                    "cur$e" ::= A "mend" (V "$a")) ;;
                   ("$a" ::= V "slot" + 26 ;;
                    ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
                    "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
                   ("cur" ::= V "cur" + V "w" ;;
                    "cur$b" ::= V "cur$b" ;;
                    "cur$e" ::= V "cur$e") ;;
                   "$v" ::= V "cur" ;;
                   "$a" ::= V "slot" + 40 ;;
                   ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
                   "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
                   "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
                   "mem"⟦V "$a"⟧ ::= V "$v" ;;
                   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
                   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
                   SKIP)) (
                 "go" ::= 0)) ;;
             ("$a" ::= V "part" + 16 ;;
              ASSERT (V "part$b" <=? V "part" + 16 &&? V "part" + 16 + 8 <=? V "part$e") ;;
              "left" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * (A "mem" (V "$a" + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1) + 256 * (A "mem" (V "$a" + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 256 * 0)))))))) ;;
             WHEN (V "left" !=? 0) (
               G "ret_fill_inline" ::= 0 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) ;;
             (CALL "end_part" [V "src" + 0, V "src$b", V "src$e", V "part" + 0, V "part$b", V "part$e"] ;;
              WHEN (G "ret_end_part" ==? 0) (
                G "ret_fill_inline" ::= 0 ;;
                G "stk_top" ::= V "$sp" ;;
                RET)) ;;
             G "ret_fill_inline" ::= V "status" ;;
             G "stk_top" ::= V "$sp" ;;
             RET) (
             (("$a" ::= V "slot" + 48 ;;
               ASSERT (V "slot$b" <=? V "slot" + 48 &&? V "slot" + 48 + 8 <=? V "slot$e") ;;
               "count" ::= A "mem" (V "$a") ;;
               "count$b" ::= A "mbase" (V "$a") ;;
               "count$e" ::= A "mend" (V "$a")) ;;
              ("$a" ::= V "slot" + 32 ;;
               ASSERT (V "slot$b" <=? V "slot" + 32 &&? V "slot" + 32 + 8 <=? V "slot$e") ;;
               "at" ::= A "mem" (V "$a") ;;
               "at$b" ::= A "mbase" (V "$a") ;;
               "at$e" ::= A "mend" (V "$a")) ;;
              ("$a" ::= V "slot" + 26 ;;
               ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
               "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              ("$a" ::= V "count" + 0 ;;
               ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
               "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
              ("cur" ::= V "at" + V "w" * V "n" ;;
               "cur$b" ::= V "at$b" ;;
               "cur$e" ::= V "at$e") ;;
              "$v" ::= V "cur" ;;
              "$a" ::= V "slot" + 40 ;;
              ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
              "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
              "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
              "mem"⟦V "$a"⟧ ::= V "$v" ;;
              "mem"⟦V "$a" + 1⟧ ::= 0 ;;
              "mem"⟦V "$a" + 2⟧ ::= 0 ;;
              "mem"⟦V "$a" + 3⟧ ::= 0 ;;
              "mem"⟦V "$a" + 4⟧ ::= 0 ;;
              "mem"⟦V "$a" + 5⟧ ::= 0 ;;
              "mem"⟦V "$a" + 6⟧ ::= 0 ;;
              "mem"⟦V "$a" + 7⟧ ::= 0 ;;
              SKIP) ;;
             ("$a" ::= V "count" + 0 ;;
              ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
              "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             ("$v" ::= BV.add 16 (V "n") 1 ;;
              "$a" ::= V "count" + 0 ;;
              ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
              "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
              "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
              SKIP) ;;
             ("$a" ::= V "slot" + 28 ;;
              ASSERT (V "slot$b" <=? V "slot" + 28 &&? V "slot" + 28 + 2 <=? V "slot$e") ;;
              "cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
             WHEN (V "cap" <=? V "n") (
               G "ret_fill_inline" ::= 0 ;;
               G "stk_top" ::= V "$sp" ;;
               RET) ;;
             CALL "fill_plain" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e", V "wk"] ;;
             G "ret_fill_inline" ::= G "ret_fill_plain" ;;
             G "stk_top" ::= V "$sp" ;;
             RET)) (
           (("$a" ::= V "slot" + 48 ;;
             ASSERT (V "slot$b" <=? V "slot" + 48 &&? V "slot" + 48 + 8 <=? V "slot$e") ;;
             "count" ::= A "mem" (V "$a") ;;
             "count$b" ::= A "mbase" (V "$a") ;;
             "count$e" ::= A "mend" (V "$a")) ;;
            ("$a" ::= V "slot" + 32 ;;
             ASSERT (V "slot$b" <=? V "slot" + 32 &&? V "slot" + 32 + 8 <=? V "slot$e") ;;
             "at" ::= A "mem" (V "$a") ;;
             "at$b" ::= A "mbase" (V "$a") ;;
             "at$e" ::= A "mend" (V "$a")) ;;
            ("$a" ::= V "slot" + 26 ;;
             ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
             "w" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("$a" ::= V "count" + 0 ;;
             ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
             "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
            ("cur" ::= V "at" + V "w" * V "n" ;;
             "cur$b" ::= V "at$b" ;;
             "cur$e" ::= V "at$e") ;;
            "$v" ::= V "cur" ;;
            "$a" ::= V "slot" + 40 ;;
            ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
            "mbase"⟦V "$a"⟧ ::= V "cur$b" ;;
            "mend"⟦V "$a"⟧ ::= V "cur$e" ;;
            "mem"⟦V "$a"⟧ ::= V "$v" ;;
            "mem"⟦V "$a" + 1⟧ ::= 0 ;;
            "mem"⟦V "$a" + 2⟧ ::= 0 ;;
            "mem"⟦V "$a" + 3⟧ ::= 0 ;;
            "mem"⟦V "$a" + 4⟧ ::= 0 ;;
            "mem"⟦V "$a" + 5⟧ ::= 0 ;;
            "mem"⟦V "$a" + 6⟧ ::= 0 ;;
            "mem"⟦V "$a" + 7⟧ ::= 0 ;;
            SKIP) ;;
           ("$a" ::= V "count" + 0 ;;
            ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
            "n" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
           ("$v" ::= BV.add 16 (V "n") 1 ;;
            "$a" ::= V "count" + 0 ;;
            ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            SKIP) ;;
           ("$a" ::= V "slot" + 28 ;;
            ASSERT (V "slot$b" <=? V "slot" + 28 &&? V "slot" + 28 + 2 <=? V "slot$e") ;;
            "cap" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
           WHEN (V "cap" <=? V "n") (
             G "ret_fill_inline" ::= 0 ;;
             G "stk_top" ::= V "$sp" ;;
             RET) ;;
           CALL "fill_plain" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e", V "wk"] ;;
           G "ret_fill_inline" ::= G "ret_fill_plain" ;;
           G "stk_top" ::= V "$sp" ;;
           RET)) (
         IF (V "rep" ==? 48) (
           ("$a" ::= V "slot" + 30 ;;
            ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
            "kind" ::= A "mem" (V "$a") + 256 * 0) ;;
           WHEN (BV.band 8 (V "kind") 15 ==? 8 ||? BV.band 8 (V "kind") 15 ==? 9) STOP ;;
           ("$a" ::= V "slot" + 48 ;;
            ASSERT (V "slot$b" <=? V "slot" + 48 &&? V "slot" + 48 + 8 <=? V "slot$e") ;;
            "count" ::= A "mem" (V "$a") ;;
            "count$b" ::= A "mbase" (V "$a") ;;
            "count$e" ::= A "mend" (V "$a")) ;;
           ("$a" ::= V "slot" + 24 ;;
            ASSERT (V "slot$b" <=? V "slot" + 24 &&? V "slot" + 24 + 2 <=? V "slot$e") ;;
            "tg" ::= A "mem" (V "$a") + 256 * (A "mem" (V "$a" + 1) + 256 * 0)) ;;
           ("$v" ::= V "tg" ;;
            "$a" ::= V "count" + 0 ;;
            ASSERT (V "count$b" <=? V "count" + 0 &&? V "count" + 0 + 2 <=? V "count$e") ;;
            "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
            "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
            SKIP) ;;
           CALL "fill_plain" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e", V "wk"] ;;
           G "ret_fill_inline" ::= G "ret_fill_plain" ;;
           G "stk_top" ::= V "$sp" ;;
           RET) (
           G "ret_fill_inline" ::= 0 ;;
           G "stk_top" ::= V "$sp" ;;
           RET))))) ;;
  G "stk_top" ::= V "$sp"

def fill_slotBody : Cmd :=
  ("$a" ::= V "slot" + 30 ;;
   ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
   "kind" ::= A "mem" (V "$a") + 256 * 0) ;;
  "s" ::= BV.band 8 (V "kind") 192 ;;
  IF (V "s" ==? 0) (
    CALL "fill_inline" [V "src" + 0, V "src$b", V "src$e", V "slot" + 0, V "slot$b", V "slot$e", V "wk"] ;;
    G "ret_fill_slot" ::= G "ret_fill_inline" ;;
    RET) (
    IF (V "s" ==? 128) (
      G "ret_fill_slot" ::= 0 ;;
      RET) (
      IF (V "s" ==? 64) (
        STOP) (
        G "ret_fill_slot" ::= 0 ;;
        RET)))

def set_slotBody : Cmd :=
  ("$v" ::= V "tg" ;;
   "$a" ::= V "slot" + 24 ;;
   ASSERT (V "slot$b" <=? V "slot" + 24 &&? V "slot" + 24 + 2 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= V "kind" ;;
   "$a" ::= V "slot" + 30 ;;
   ASSERT (V "slot$b" <=? V "slot" + 30 &&? V "slot" + 30 + 1 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   SKIP) ;;
  ("$v" ::= V "w" ;;
   "$a" ::= V "slot" + 26 ;;
   ASSERT (V "slot$b" <=? V "slot" + 26 &&? V "slot" + 26 + 2 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= V "cap" ;;
   "$a" ::= V "slot" + 28 ;;
   ASSERT (V "slot$b" <=? V "slot" + 28 &&? V "slot" + 28 + 2 <=? V "slot$e") ;;
   "mem"⟦V "$a" + 0⟧ ::= BV.cast 8 (V "$v" / 1) ;;
   "mem"⟦V "$a" + 1⟧ ::= BV.cast 8 (V "$v" / 256) ;;
   SKIP) ;;
  ("$v" ::= V "at" ;;
   "$a" ::= V "slot" + 32 ;;
   ASSERT (V "slot$b" <=? V "slot" + 32 &&? V "slot" + 32 + 8 <=? V "slot$e") ;;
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
  ("$v" ::= V "at" ;;
   "$a" ::= V "slot" + 40 ;;
   ASSERT (V "slot$b" <=? V "slot" + 40 &&? V "slot" + 40 + 8 <=? V "slot$e") ;;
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
  ("$v" ::= V "count" ;;
   "$a" ::= V "slot" + 48 ;;
   ASSERT (V "slot$b" <=? V "slot" + 48 &&? V "slot" + 48 + 8 <=? V "slot$e") ;;
   "mbase"⟦V "$a"⟧ ::= V "count$b" ;;
   "mend"⟦V "$a"⟧ ::= V "count$e" ;;
   "mem"⟦V "$a"⟧ ::= V "$v" ;;
   "mem"⟦V "$a" + 1⟧ ::= 0 ;;
   "mem"⟦V "$a" + 2⟧ ::= 0 ;;
   "mem"⟦V "$a" + 3⟧ ::= 0 ;;
   "mem"⟦V "$a" + 4⟧ ::= 0 ;;
   "mem"⟦V "$a" + 5⟧ ::= 0 ;;
   "mem"⟦V "$a" + 6⟧ ::= 0 ;;
   "mem"⟦V "$a" + 7⟧ ::= 0 ;;
   SKIP) ;;
  ("none" ::= 0 ;;
   "none$b" ::= 0 ;;
   "none$e" ::= 0) ;;
  "$v" ::= V "none" ;;
  "$a" ::= V "slot" + 56 ;;
  ASSERT (V "slot$b" <=? V "slot" + 56 &&? V "slot" + 56 + 8 <=? V "slot$e") ;;
  "mbase"⟦V "$a"⟧ ::= V "none$b" ;;
  "mend"⟦V "$a"⟧ ::= V "none$e" ;;
  "mem"⟦V "$a"⟧ ::= V "$v" ;;
  "mem"⟦V "$a" + 1⟧ ::= 0 ;;
  "mem"⟦V "$a" + 2⟧ ::= 0 ;;
  "mem"⟦V "$a" + 3⟧ ::= 0 ;;
  "mem"⟦V "$a" + 4⟧ ::= 0 ;;
  "mem"⟦V "$a" + 5⟧ ::= 0 ;;
  "mem"⟦V "$a" + 6⟧ ::= 0 ;;
  "mem"⟦V "$a" + 7⟧ ::= 0 ;;
  SKIP

/-- A decoder of a tagged binary message format into a constant-layout record of integer
fields (80 bytes, zeroed first): field 1, up to four 32-bit signed values at
4, their count at 0; field 2, an 8-bit unsigned value at 21, presence byte
at 20; field 3, a 64-bit zig-zag value at 24; field 4, a 16-bit signed value
at 34, presence byte at 32; field 5, up to two 32-bit words at 40, their
count at 36; field 6, a flag byte at 48; field 7, a 64-bit word at 56;
fields 8 and 9, alternatives sharing 8 bytes at 72 (a 32-bit signed value, a
64-bit unsigned value), the number of the one present at 64. Repeated fields
accept runBody runs. `find_slot` gives the slot of each field number, as the
record's description would; other fields are skipped. Array fields are
narrowed to their extent. The decoder is the library code. -/
def program : Program where
  ints := [("mem_cap" : GVar), ("heap_top" : GVar), ("stk_cap" : GVar), ("stk_top" : GVar), ("ret_malloc" : GVar), ("ret_malloc$b" : GVar), ("ret_malloc$e" : GVar), ("ret_alloca" : GVar), ("ret_alloca$b" : GVar), ("ret_alloca$e" : GVar), ("ret_galloc" : GVar), ("ret_galloc$b" : GVar), ("ret_galloc$e" : GVar), ("ret_calloc" : GVar), ("ret_calloc$b" : GVar), ("ret_calloc$e" : GVar), ("ret_realloc" : GVar), ("ret_realloc$b" : GVar), ("ret_realloc$e" : GVar), ("ret_memcpy" : GVar), ("ret_memcpy$b" : GVar), ("ret_memcpy$e" : GVar), ("ret_memmove" : GVar), ("ret_memmove$b" : GVar), ("ret_memmove$e" : GVar), ("ret_memset" : GVar), ("ret_memset$b" : GVar), ("ret_memset$e" : GVar), ("ret_memchr" : GVar), ("ret_memchr$b" : GVar), ("ret_memchr$e" : GVar), ("ret_memcmp" : GVar), ("ret_strlen" : GVar), ("$n" : GVar), ("$in" : GVar), ("$in$b" : GVar), ("$in$e" : GVar), ("ret_take_src" : GVar), ("ret_read_n" : GVar), ("ret_read_one" : GVar), ("ret_get_v32" : GVar), ("ret_get_v64" : GVar), ("ret_skip_v" : GVar), ("ret_skip_run" : GVar), ("ret_read_key" : GVar), ("ret_skip_item" : GVar), ("ret_get_z64" : GVar), ("ret_get_f32" : GVar), ("ret_get_f64" : GVar), ("ret_open_part" : GVar), ("ret_end_part" : GVar), ("ret_get_flag" : GVar), ("ret_put_flag" : GVar), ("ret_put_int" : GVar), ("ret_put_blob" : GVar), ("ret_put_text" : GVar), ("ret_put_exact" : GVar), ("ret_fill_plain" : GVar), ("ret_fill_inline" : GVar), ("ret_fill_slot" : GVar), ("h_src" : GVar), ("h_src$b" : GVar), ("h_src$e" : GVar), ("h_wk" : GVar), ("h_wk$b" : GVar), ("h_wk$e" : GVar), ("h_tag" : GVar), ("h_tag$b" : GVar), ("h_tag$e" : GVar), ("h_end" : GVar), ("h_end$b" : GVar), ("h_end$e" : GVar), ("h_count" : GVar), ("h_ok" : GVar), ("h_go" : GVar), ("h_w" : GVar), ("h_rec" : GVar), ("h_rec$b" : GVar), ("h_rec$e" : GVar), ("h_slot" : GVar), ("h_slot$b" : GVar), ("h_slot$e" : GVar), ("ret_find_slot" : GVar)]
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
    (("main", proc [] ["tg", "$a", "$v"] mainBody) : PName × Proc),
    (("find_slot", proc ["slot", "slot$b", "slot$e", "rec", "rec$b", "rec$e", "tg"] ["f", "f$b", "f$e", "c", "c$b", "c$e", "$a", "$v"] find_slotBody) : PName × Proc),
    (("take_src", proc ["src", "src$b", "src$e", "buf", "buf$b", "buf$e", "count"] ["from", "from$b", "from$e", "t", "t$b", "t$e", "$a", "$v"] take_srcBody) : PName × Proc),
    (("read_n", proc ["src", "src$b", "src$e", "buf", "buf$b", "buf$e", "count"] ["left", "$a", "$v"] read_nBody) : PName × Proc),
    (("read_one", proc ["src", "src$b", "src$e", "buf", "buf$b", "buf$e"] ["at", "at$b", "at$e", "left", "c", "$a", "$v"] read_oneBody) : PName × Proc),
    (("open_src", proc ["out", "out$b", "out$e", "buf", "buf$b", "buf$e", "len"] ["none", "none$b", "none$e", "$a", "$v"] open_srcBody) : PName × Proc),
    (("get_v32", proc ["src", "src$b", "src$e", "dest", "dest$b", "dest$e"] ["bp", "bp$b", "bp$e", "b", "result", "pos", "sx", "go", "$a", "$v", "$sp"] get_v32Body) : PName × Proc),
    (("get_v64", proc ["src", "src$b", "src$e", "dest", "dest$b", "dest$e"] ["bp", "bp$b", "bp$e", "b", "result", "pos", "go", "$a", "$v", "$sp"] get_v64Body) : PName × Proc),
    (("skip_v", proc ["src", "src$b", "src$e"] ["bp", "bp$b", "bp$e", "b", "go", "$a", "$v", "$sp"] skip_vBody) : PName × Proc),
    (("skip_run", proc ["src", "src$b", "src$e"] ["lp", "lp$b", "lp$e", "none", "none$b", "none$e", "n", "$a", "$v", "$sp"] skip_runBody) : PName × Proc),
    (("read_key", proc ["src", "src$b", "src$e", "wk", "wk$b", "wk$e", "tag", "tag$b", "tag$e", "at_end", "at_end$b", "at_end$e"] ["tp", "tp$b", "tp$e", "left", "k", "$a", "$v", "$sp"] read_keyBody) : PName × Proc),
    (("skip_item", proc ["src", "src$b", "src$e", "wk"] ["none", "none$b", "none$e", "$a", "$v"] skip_itemBody) : PName × Proc),
    (("get_z64", proc ["src", "src$b", "src$e", "dest", "dest$b", "dest$e"] ["vp", "vp$b", "vp$e", "value", "$a", "$v", "$sp"] get_z64Body) : PName × Proc),
    (("get_f32", proc ["src", "src$b", "src$e", "dest", "dest$b", "dest$e"] ["u", "u$b", "u$e", "x", "$a", "$v", "$sp"] get_f32Body) : PName × Proc),
    (("get_f64", proc ["src", "src$b", "src$e", "dest", "dest$b", "dest$e"] ["u", "u$b", "u$e", "x", "$a", "$v", "$sp"] get_f64Body) : PName × Proc),
    (("open_part", proc ["src", "src$b", "src$e", "part", "part$b", "part$e"] ["np", "np$b", "np$e", "n", "left", "$a", "$v", "$sp"] open_partBody) : PName × Proc),
    (("end_part", proc ["src", "src$b", "src$e", "part", "part$b", "part$e"] ["none", "none$b", "none$e", "at", "at$b", "at$e", "left", "$a", "$v"] end_partBody) : PName × Proc),
    (("get_flag", proc ["src", "src$b", "src$e", "dest", "dest$b", "dest$e"] ["vp", "vp$b", "vp$e", "value", "$a", "$v", "$sp"] get_flagBody) : PName × Proc),
    (("put_flag", proc ["src", "src$b", "src$e", "slot", "slot$b", "slot$e"] ["d", "d$b", "d$e", "$a", "$v"] put_flagBody) : PName × Proc),
    (("put_int", proc ["src", "src$b", "src$e", "slot", "slot$b", "slot$e"] [("vp" : Var), ("vp$b" : Var), ("vp$e" : Var), ("sp" : Var), ("sp$b" : Var), ("sp$e" : Var), ("d" : Var), ("d$b" : Var), ("d$e" : Var), ("kind" : Var), ("w" : Var), ("value" : Var), ("sv" : Var), ("fitted" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] put_intBody) : PName × Proc),
    (("put_blob", proc ["src", "src$b", "src$e", "slot", "slot$b", "slot$e"] ["np", "np$b", "np$e", "dest", "dest$b", "dest$e", "body", "body$b", "body$e", "n", "need", "kind", "w", "$a", "$v", "$sp"] put_blobBody) : PName × Proc),
    (("put_text", proc ["src", "src$b", "src$e", "slot", "slot$b", "slot$e"] ["np", "np$b", "np$e", "dest", "dest$b", "dest$e", "n", "need", "kind", "w", "$a", "$v", "$sp"] put_textBody) : PName × Proc),
    (("put_exact", proc ["src", "src$b", "src$e", "slot", "slot$b", "slot$e"] ["np", "np$b", "np$e", "d", "d$b", "d$e", "n", "w", "$a", "$v", "$sp"] put_exactBody) : PName × Proc),
    (("fill_plain", proc ["src", "src$b", "src$e", "slot", "slot$b", "slot$e", "wk"] ["d", "d$b", "d$e", "kind", "k", "$a", "$v"] fill_plainBody) : PName × Proc),
    (("fill_inline", proc ["src", "src$b", "src$e", "slot", "slot$b", "slot$e", "wk"] [("count" : Var), ("count$b" : Var), ("count$e" : Var), ("at" : Var), ("at$b" : Var), ("at$e" : Var), ("cur" : Var), ("cur$b" : Var), ("cur$e" : Var), ("part" : Var), ("part$b" : Var), ("part$e" : Var), ("kind" : Var), ("rep" : Var), ("n" : Var), ("w" : Var), ("cap" : Var), ("left" : Var), ("c" : Var), ("go" : Var), ("status" : Var), ("tg" : Var), ("$a" : Var), ("$v" : Var), ("$sp" : Var)] fill_inlineBody) : PName × Proc),
    (("fill_slot", proc ["src", "src$b", "src$e", "slot", "slot$b", "slot$e", "wk"] ["kind", "s", "$a", "$v"] fill_slotBody) : PName × Proc),
    (("set_slot", proc ["slot", "slot$b", "slot$e", "tg", "kind", "w", "cap", "at", "at$b", "at$e", "count", "count$b", "count$e"] ["none", "none$b", "none$e", "$a", "$v"] set_slotBody) : PName × Proc)]
  main := "main"

/-! ## Specification -/

/-- What the harness assumes of the entry state: the input (`$n` bytes from
address 1) fits, with `16384` cells to spare for the heap before
`mem_cap`; the heap and the stack (`stk_cap` cells beyond `mem_cap`) are at
most `2^48` cells; memory holds bytes; no cell carries pointer bounds. -/
def memPre : Assn := fun σ =>
  0 ≤ σ.gv "$n" ∧ 2 + σ.gv "$n" ≤ σ.gv "mem_cap" ∧
    σ.gv "mem_cap" ≤ 2 ^ 48 ∧ 0 ≤ σ.gv "stk_cap" ∧ σ.gv "stk_cap" ≤ 2 ^ 48 ∧
    (∀ x ∈ σ.arr "mem", 0 ≤ x ∧ x < 256) ∧
    (∀ x ∈ σ.arr "mbase", x = 0) ∧ (∀ x ∈ σ.arr "mend", x = 0) ∧
    1 + σ.gv "$n" + 16384 ≤ σ.gv "mem_cap"

/-- Memory safety: no run faults from an entry state `memPre` admits. -/
def spec : Spec where
  pre := memPre
  post := fun _ _ => True

end LHL.Bench.Memsafe.T666
