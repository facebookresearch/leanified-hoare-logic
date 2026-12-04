/-
  SPDX-License-Identifier: Apache-2.0

  google-authenticator-libpam (1.11).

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

namespace LHL.Bench.Clib.Gauthpam

def base32_decodeBody : Cmd :=
  "buffer" ::= BV.lit 32 0 ;;
  "bitsLeft" ::= 0 ;;
  "count" ::= 0 ;;
  "ptr" ::= V "encoded" ;;
  WHILE (BV.slt 32 (V "count") (V "bufSize") &&? !? (BV.eq 8 (A "mem" (V "ptr")) 0)) (
    "ch" ::= BV.cast 8 (A "mem" (V "ptr")) ;;
    IF (V "ch" ==? 32 ||? V "ch" ==? 9 ||? V "ch" ==? 13 ||? V "ch" ==? 10 ||? V "ch" ==? 45) (
      SKIP) (
      "buffer" ::= BV.shl 32 (V "buffer") 5 ;;
      IF (V "ch" ==? 48) (
        "ch" ::= 79) (
        IF (V "ch" ==? 49) ("ch" ::= 76) (WHEN (V "ch" ==? 56) ("ch" ::= 66))) ;;
      IF (V "ch" >=? 65 &&? V "ch" <=? 90 ||? V "ch" >=? 97 &&? V "ch" <=? 122) (
        "ch" ::= BV.cast 8 (BV.sub 32 (BV.band 32 (V "ch") 31) 1)) (
        IF (V "ch" >=? 50 &&? V "ch" <=? 55) (
          "ch" ::= BV.cast 8 (BV.sub 32 (V "ch") 24)) (
          RETURN (-1))) ;;
      "buffer" ::= BV.bor 32 (V "buffer") (V "ch") ;;
      "bitsLeft" ::= V "bitsLeft" + 5 ;;
      WHEN (V "bitsLeft" >=? 8) (
        "mem"⟦V "result" + V "count"⟧ ::= BV.cast 8 (BV.lshr 32 (V "buffer") (V "bitsLeft" - 8)) ;;
        "count" ::= V "count" + 1 ;;
        "bitsLeft" ::= V "bitsLeft" - 8)) ;;
    "ptr" ::= V "ptr" + 1) ;;
  WHEN (BV.slt 32 (V "count") (V "bufSize")) ("mem"⟦V "result" + V "count"⟧ ::= 0) ;;
  RETURN (V "count")

/-- base32.c:22-62. Decodes the NUL-terminated base32 text at `encoded` (separators skipped, `0`, `1`, `8` read as `O`, `L`, `B`, either case) into at most `bufSize` bytes at `result`, NUL-terminated when there is room; the number of bytes, or -1 at an invalid character. -/
def base32_decode : Proc :=
  proc ["encoded", "result", "bufSize"] ["buffer", "bitsLeft", "count", "ptr", "ch"] base32_decodeBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("base32_decode", base32_decode)]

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

end LHL.Bench.Clib.Gauthpam
