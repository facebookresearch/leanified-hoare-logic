/-
  SPDX-License-Identifier: 0BSD

  RHash librhash (1.4.6).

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

namespace LHL.Bench.Clib.Rhash

def rhash_byte_to_base32Body : Cmd :=
  IF (V "upper_case" !=? 0) ("a" ::= 65) ("a" ::= 97) ;;
  "shift" ::= BV.lit 32 0 ;;
  "e" ::= V "src" + V "length" ;;
  WHILE (V "src" <? V "e") (
    IF (BV.ult 32 3 (V "shift")) (
      "word" ::= BV.cast 8 (BV.band 32 (A "mem" (V "src")) (BV.lshr 32 255 (V "shift"))) ;;
      "shift" ::= BV.urem 32 (BV.add 32 (V "shift") 5) 8 ;;
      "word" ::= BV.cast 8 (BV.shl 32 (V "word") (V "shift")) ;;
      WHEN (V "src" + 1 <? V "e") (
        "word" ::= BV.cast 8 (BV.bor 32 (V "word") (BV.lshr 32 (A "mem" (V "src" + 1)) (BV.sub 32 8 (V "shift"))))) ;;
      "src" ::= V "src" + 1) (
      "shift" ::= BV.urem 32 (BV.add 32 (V "shift") 5) 8 ;;
      "word" ::= BV.cast 8 (BV.band 32 (BV.lshr 32 (A "mem" (V "src")) (BV.band 32 (BV.sub 32 8 (V "shift")) 7)) 31) ;;
      WHEN (BV.eq 32 (V "shift") 0) ("src" ::= V "src" + 1)) ;;
    IF (V "word" <? 26) (
      "mem"⟦V "dst"⟧ ::= BV.cast 8 (BV.add 32 (V "word") (V "a"))) (
      "mem"⟦V "dst"⟧ ::= BV.cast 8 (BV.sub 32 (BV.add 32 (V "word") 50) 26)) ;;
    "dst" ::= V "dst" + 1) ;;
  "mem"⟦V "dst"⟧ ::= 0

/-- hex.c:49-71. The base32 text of the `length` bytes at `src` (RFC 4648 alphabet, upper case when `upper_case` is non-zero, no padding) and its NUL, written at `dst`. -/
def rhash_byte_to_base32 : Proc :=
  proc ["dst", "src", "length", "upper_case"] ["a", "shift", "word", "e"] rhash_byte_to_base32Body

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("rhash_byte_to_base32", rhash_byte_to_base32)]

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

end LHL.Bench.Clib.Rhash
