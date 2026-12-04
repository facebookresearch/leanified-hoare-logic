/-
  SPDX-License-Identifier: CC0-1.0

  BitArray (Debian libbitarray 2.0).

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

namespace LHL.Bench.Clib.Bitarray

def trailing_zerosBody : Cmd :=
  WHEN (BV.eq 64 (V "x") 0) (RETURN 64) ;;
  "n" ::= BV.lit 64 0 ;;
  WHILE (BV.eq 64 (BV.band 64 (V "x") 1) 0) (
    "x" ::= BV.lshr 64 (V "x") 1 ;;
    "n" ::= BV.add 64 (V "n") 1) ;;
  RETURN (V "n")

/-- bit_macros.h:22. `trailing_zeros(x)` on a `uint64_t`: the number of low zero bits of `x`, 64 for 0. -/
def trailing_zeros : Proc :=
  proc ["x"] ["n"] trailing_zerosBody

def bit_array_find_next_set_bitBody : Cmd :=
  ASSERT (BV.ult 64 (V "offset") (A "mem" (V "bitarr" + 1))) ;;
  WHEN (BV.eq 64 (A "mem" (V "bitarr" + 1)) 0 ||? !? (BV.ult 64 (V "offset") (A "mem" (V "bitarr" + 1)))) (
    RETURN 0) ;;
  "i" ::= BV.lshr 64 (V "offset") 6 ;;
  IF (BV.eq 64 (BV.band 64 (V "offset") 63) 0) (
    "mask" ::= BV.lit 64 0) (
    "mask" ::= BV.lshr 64 (BV.compl 64 0) (BV.sub 64 64 (BV.band 64 (V "offset") 63))) ;;
  "w" ::= BV.band 64 (A "mem" (A "mem" (V "bitarr") + V "i")) (BV.compl 64 (V "mask")) ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0) (
    WHEN (BV.ult 64 0 (V "w")) (
      "tz" ::= CALL "trailing_zeros" [V "w"] ;;
      "pos" ::= BV.add 64 (BV.mul 64 (V "i") 64) (V "tz") ;;
      IF (BV.ult 64 (V "pos") (A "mem" (V "bitarr" + 1))) (
        "mem"⟦V "result"⟧ ::= V "pos" ;;
        RETURN 1) (
        RETURN 0)) ;;
    "i" ::= BV.add 64 (V "i") 1 ;;
    IF (BV.ule 64 (A "mem" (V "bitarr" + 2)) (V "i")) (
      "go" ::= 0) (
      "w" ::= A "mem" (A "mem" (V "bitarr") + V "i"))) ;;
  RETURN 0

/-- bit_array.c:1022-1044. The index of the first set bit at or after `offset` into `*result`, and 1; 0 when there is none below `num_of_bits`. -/
def bit_array_find_next_set_bit : Proc :=
  proc ["bitarr", "offset", "result"] ["i", "w", "mask", "pos", "tz", "go"] bit_array_find_next_set_bitBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("trailing_zeros", trailing_zeros),
  ("bit_array_find_next_set_bit", bit_array_find_next_set_bit)]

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

end LHL.Bench.Clib.Bitarray
