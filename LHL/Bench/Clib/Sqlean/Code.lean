/-
  SPDX-License-Identifier: MIT

  sqlean 0.28.4.

  The transcribed C functions as LHL procedures.

  Generated benchmark module (do not edit).  Imports only `LHL.Core`,
  `LHL.Notation` and the shared C library procedures
  (`LHL.Bench.Clib.Memory`); well-formedness is checked in `Wf.lean`, the
  contracts are `Contracts.lean`.  The upstream licence and copyright
  notices: `NOTICE` (clib).

  No driver: each function is a task of its own.  Memory is the array
  `mem` of `mem_cap` cells; a pointer is a cell offset, one cell per C
  object of the element type (`uint8_t`, `uint32_t`, a structure field),
  cell zero is null, and C widths are explicit bit-vector operations.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Clib.Sqlean

def base85_decodeBody : Cmd :=
  "pos" ::= BV.lit 64 0 ;;
  "i" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "i") (V "len")) (
    IF (A "mem" (V "src" + V "i") ==? 122) (
      ("mem"⟦V "dst" + V "pos"⟧ ::= 0 ;;
       "pos" ::= BV.add 64 (V "pos") 1) ;;
      ("mem"⟦V "dst" + V "pos"⟧ ::= 0 ;;
       "pos" ::= BV.add 64 (V "pos") 1) ;;
      ("mem"⟦V "dst" + V "pos"⟧ ::= 0 ;;
       "pos" ::= BV.add 64 (V "pos") 1) ;;
      ("mem"⟦V "dst" + V "pos"⟧ ::= 0 ;;
       "pos" ::= BV.add 64 (V "pos") 1) ;;
      "i" ::= BV.add 64 (V "i") 1) (
      IF (BV.ult 64 (BV.sub 64 (V "len") (V "i")) 5) (
        "group_len" ::= BV.sub 64 (V "len") (V "i")) (
        "group_len" ::= BV.lit 64 5) ;;
      WHEN (BV.eq 64 (V "group_len") 1) (RETURN 0) ;;
      "k" ::= BV.lit 64 0 ;;
      WHILE (BV.ult 64 (V "k") 5) (
        IF (BV.ule 64 (V "group_len") (V "k")) (
          IF (V "k" ==? 0) (
            "d0" ::= 84) (
            IF (V "k" ==? 1) (
              "d1" ::= 84) (
              IF (V "k" ==? 2) ("d2" ::= 84) (IF (V "k" ==? 3) ("d3" ::= 84) ("d4" ::= 84))))) (
          "digit" ::= BV.sub 8 (A "mem" (V "src" + V "i" + V "k")) 33 ;;
          WHEN (BV.slt 32 84 (V "digit")) (RETURN 0) ;;
          IF (V "k" ==? 0) (
            "d0" ::= V "digit") (
            IF (V "k" ==? 1) (
              "d1" ::= V "digit") (
              IF (V "k" ==? 2) (
                "d2" ::= V "digit") (
                IF (V "k" ==? 3) ("d3" ::= V "digit") ("d4" ::= V "digit"))))) ;;
        "k" ::= BV.add 64 (V "k") 1) ;;
      "tuple" ::= BV.add 64 (BV.add 64 (BV.add 64 (BV.add 64 (BV.mul 64 (V "d0") 52200625) (BV.mul 64 (V "d1") 614125)) (BV.mul 64 (V "d2") 7225)) (BV.mul 64 (V "d3") 85)) (V "d4") ;;
      WHEN (BV.ult 64 4294967295 (V "tuple")) (RETURN 0) ;;
      "t0" ::= BV.cast 8 (BV.band 64 (BV.lshr 64 (V "tuple") 24) 255) ;;
      "t1" ::= BV.cast 8 (BV.band 64 (BV.lshr 64 (V "tuple") 16) 255) ;;
      "t2" ::= BV.cast 8 (BV.band 64 (BV.lshr 64 (V "tuple") 8) 255) ;;
      "t3" ::= BV.cast 8 (BV.band 64 (V "tuple") 255) ;;
      "k" ::= BV.lit 64 0 ;;
      WHILE (BV.ult 64 (BV.add 64 (V "k") 1) (V "group_len")) (
        IF (V "k" ==? 0) (
          "mem"⟦V "dst" + V "pos"⟧ ::= V "t0" ;;
          "pos" ::= BV.add 64 (V "pos") 1) (
          IF (V "k" ==? 1) (
            "mem"⟦V "dst" + V "pos"⟧ ::= V "t1" ;;
            "pos" ::= BV.add 64 (V "pos") 1) (
            IF (V "k" ==? 2) (
              "mem"⟦V "dst" + V "pos"⟧ ::= V "t2" ;;
              "pos" ::= BV.add 64 (V "pos") 1) (
              "mem"⟦V "dst" + V "pos"⟧ ::= V "t3" ;;
              "pos" ::= BV.add 64 (V "pos") 1))) ;;
        "k" ::= BV.add 64 (V "k") 1) ;;
      "i" ::= BV.add 64 (V "i") 5)) ;;
  "mem"⟦V "out_len"⟧ ::= V "pos" ;;
  RETURN 1

/-- base85.c:89-150. Decodes the Ascii85 text `[src, src + len)` (no delimiters, `z` for four zero bytes) into `dst`: returns 1 and stores the decoded length in `*out_len`, or returns 0 at the first invalid group, the bytes of the groups before it written. -/
def base85_decode : Proc :=
  proc ["src", "len", "dst", "out_len"] ["pos", "i", "group_len", "k", "digit", "d0", "d1", "d2", "d3", "d4", "tuple", "t0", "t1", "t2", "t3"] base85_decodeBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("base85_decode", base85_decode)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap")]

/-- The library's globals and procedures, for well-formedness (`Wf.lean`): the
library has no driver, so there is no `main`. -/
def library : Program where
  ints := ints
  arrays := arrays
  procs := procs
  main := "main"

end LHL.Bench.Clib.Sqlean
