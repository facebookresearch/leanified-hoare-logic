/-
  SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

  WebAssembly Micro Runtime (WAMR 2.4.3).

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

namespace LHL.Bench.Clib.Wamr

def bh_leb_readBody : Cmd :=
  "result" ::= BV.lit 64 0 ;;
  "shift" ::= BV.lit 32 0 ;;
  "offset" ::= BV.lit 32 0 ;;
  "bcnt" ::= BV.lit 32 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0) (
    WHEN (BV.ult 32 (BV.udiv 32 (BV.add 32 (V "maxbits") 6) 7) (BV.add 32 (V "bcnt") 1)) (
      RETURN 1) ;;
    WHEN (V "buf" + V "offset" + 1 <? V "buf" ||? V "buf_end" <? V "buf" + V "offset" + 1) (
      RETURN 3) ;;
    "byte" ::= A "mem" (V "buf" + V "offset") ;;
    "offset" ::= BV.add 32 (V "offset") 1 ;;
    "result" ::= BV.bor 64 (V "result") (BV.shl 64 (BV.band 64 (V "byte") 127) (V "shift")) ;;
    "shift" ::= BV.add 32 (V "shift") 7 ;;
    "bcnt" ::= BV.add 32 (V "bcnt") 1 ;;
    WHEN (BV.eq 64 (BV.band 64 (V "byte") 128) 0) ("go" ::= 0)) ;;
  IF (V "sign" ==? 0 &&? BV.eq 32 (V "maxbits") 32 &&? BV.ule 32 (V "maxbits") (V "shift")) (
    WHEN (!? (BV.eq 32 (BV.band 32 (BV.cast 8 (V "byte")) 240) 0)) (RETURN 2)) (
    IF (V "sign" !=? 0 &&? BV.eq 32 (V "maxbits") 32) (
      IF (BV.ult 32 (V "shift") (V "maxbits")) (
        WHEN (!? (BV.eq 32 (BV.band 32 (BV.cast 8 (V "byte")) 64) 0)) (
          "result" ::= BV.bor 64 (V "result") (BV.shl 64 (BV.compl 64 (BV.lit 64 0)) (V "shift")))) (
        IF (BV.eq 32 (BV.band 32 (BV.cast 8 (V "byte")) 8) 0) (
          "sign_bit_set" ::= 0) (
          "sign_bit_set" ::= 1) ;;
        "top_bits" ::= BV.band 32 (BV.cast 8 (V "byte")) 240 ;;
        WHEN (V "sign_bit_set" !=? 0 &&? !? (BV.eq 32 (V "top_bits") 112) ||? V "sign_bit_set" ==? 0 &&? !? (BV.eq 32 (V "top_bits") 0)) (
          RETURN 2))) (
      WHEN (V "sign" !=? 0 &&? BV.eq 32 (V "maxbits") 64) (
        IF (BV.ult 32 (V "shift") (V "maxbits")) (
          WHEN (!? (BV.eq 32 (BV.band 32 (BV.cast 8 (V "byte")) 64) 0)) (
            "result" ::= BV.bor 64 (V "result") (BV.shl 64 (BV.compl 64 (BV.lit 64 0)) (V "shift")))) (
          IF (BV.eq 32 (BV.band 32 (BV.cast 8 (V "byte")) 1) 0) (
            "sign_bit_set" ::= 0) (
            "sign_bit_set" ::= 1) ;;
          "top_bits" ::= BV.band 32 (BV.cast 8 (V "byte")) 254 ;;
          WHEN (V "sign_bit_set" !=? 0 &&? !? (BV.eq 32 (V "top_bits") 126) ||? V "sign_bit_set" ==? 0 &&? !? (BV.eq 32 (V "top_bits") 0)) (
            RETURN 2))))) ;;
  "mem"⟦V "p_offset"⟧ ::= V "offset" ;;
  "mem"⟦V "p_result"⟧ ::= V "result" ;;
  RETURN 0

/-- bh_leb128.c:8-77. Reads the LEB128 number of at most `maxbits` bits (signed when `sign`) at `[buf, buf_end)`: on success stores its value in `*p_result` and its length in `*p_offset` and returns 0; otherwise returns the error status and stores nothing. -/
def bh_leb_read : Proc :=
  proc ["buf", "buf_end", "maxbits", "sign", "p_result", "p_offset"] ["result", "shift", "offset", "bcnt", "byte", "go", "sign_bit_set", "top_bits"] bh_leb_readBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("bh_leb_read", bh_leb_read)]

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

end LHL.Bench.Clib.Wamr
