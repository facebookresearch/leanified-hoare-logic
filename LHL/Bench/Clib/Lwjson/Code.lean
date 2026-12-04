/-
  SPDX-License-Identifier: MIT

  LwJSON v1.10.1.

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
import LHL.Bench.Clib.Memory

namespace LHL.Bench.Clib.Lwjson

def prv_hex_valBody : Cmd :=
  IF (BV.ule 32 48 (V "chr") &&? BV.ule 32 (V "chr") 57) (
    RETURN (BV.sub 32 (V "chr") 48)) (
    IF (BV.ule 32 97 (V "chr") &&? BV.ule 32 (V "chr") 102) (
      RETURN (BV.add 32 (BV.sub 32 (V "chr") 97) 10)) (
      IF (BV.ule 32 65 (V "chr") &&? BV.ule 32 (V "chr") 70) (
        RETURN (BV.add 32 (BV.sub 32 (V "chr") 65) 10)) (
        RETURN (BV.lit 32 (-1)))))

/-- lwjson_utils.c:149-159. The value of a hexadecimal digit, -1 for another character. -/
def prv_hex_val : Proc :=
  proc ["chr"] [] prv_hex_valBody

def prv_parse_hex4Body : Cmd :=
  "mem"⟦V "value"⟧ ::= BV.lit 32 0 ;;
  "idx" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "idx") 4) (
    "val" ::= CALL "prv_hex_val" [A "mem" (V "input" + V "idx")] ;;
    WHEN (BV.slt 32 (V "val") 0) (RETURN 0) ;;
    "mem"⟦V "value"⟧ ::= BV.bor 32 (BV.shl 32 (A "mem" (V "value")) 4) (V "val") ;;
    "idx" ::= BV.add 64 (V "idx") 1) ;;
  RETURN 1

/-- lwjson_utils.c:167-178. Four hexadecimal digits into `*value`; 1, or 0 at the first non-digit (with `*value` holding the digits before it). -/
def prv_parse_hex4 : Proc :=
  proc ["input", "value"] ["idx", "val"] prv_parse_hex4Body

def lwjson_utils_utf8_encodeBody : Cmd :=
  IF (BV.ult 32 (V "code_point") 128) (
    "mem"⟦V "output"⟧ ::= BV.cast 8 (V "code_point") ;;
    RETURN 1) (
    IF (BV.ult 32 (V "code_point") 2048) (
      "mem"⟦V "output"⟧ ::= BV.cast 8 (BV.bor 32 192 (BV.lshr 32 (V "code_point") 6)) ;;
      "mem"⟦V "output" + 1⟧ ::= BV.cast 8 (BV.bor 32 128 (BV.band 32 (V "code_point") 63)) ;;
      RETURN 2) (
      IF (BV.ult 32 (V "code_point") 65536) (
        "mem"⟦V "output"⟧ ::= BV.cast 8 (BV.bor 32 224 (BV.lshr 32 (V "code_point") 12)) ;;
        "mem"⟦V "output" + 1⟧ ::= BV.cast 8 (BV.bor 32 128 (BV.band 32 (BV.lshr 32 (V "code_point") 6) 63)) ;;
        "mem"⟦V "output" + 2⟧ ::= BV.cast 8 (BV.bor 32 128 (BV.band 32 (V "code_point") 63)) ;;
        RETURN 3) (
        IF (BV.ule 32 (V "code_point") 1114111) (
          "mem"⟦V "output"⟧ ::= BV.cast 8 (BV.bor 32 240 (BV.lshr 32 (V "code_point") 18)) ;;
          "mem"⟦V "output" + 1⟧ ::= BV.cast 8 (BV.bor 32 128 (BV.band 32 (BV.lshr 32 (V "code_point") 12) 63)) ;;
          "mem"⟦V "output" + 2⟧ ::= BV.cast 8 (BV.bor 32 128 (BV.band 32 (BV.lshr 32 (V "code_point") 6) 63)) ;;
          "mem"⟦V "output" + 3⟧ ::= BV.cast 8 (BV.bor 32 128 (BV.band 32 (V "code_point") 63)) ;;
          RETURN 4) (
          RETURN 0))))

/-- lwjson_utils.c:186-208. The UTF-8 encoding of `code_point` at `output`; its length, 0 above `0x10FFFF`. -/
def lwjson_utils_utf8_encode : Proc :=
  proc ["code_point", "output"] [] lwjson_utils_utf8_encodeBody

def lwjson_utils_unescape_seqBody : Cmd :=
  WHEN (V "input" ==? 0 ||? V "output" ==? 0 ||? V "consumed" ==? 0 ||? V "written" ==? 0) (
    RETURN 8) ;;
  WHEN (BV.ult 64 (V "input_len") 2 ||? !? (BV.eq 32 (A "mem" (V "input")) 92)) (RETURN 2) ;;
  WHEN (BV.eq 32 (A "mem" (V "input" + 1)) 117) (
    WHEN (BV.ult 64 (V "input_len") 6) (RETURN 2) ;;
    "ok" ::= CALL "prv_parse_hex4" [V "input" + 2, V "sp"] ;;
    WHEN (BV.eq 32 (V "ok") 0) (RETURN 2) ;;
    "mem"⟦V "consumed"⟧ ::= BV.lit 64 6 ;;
    IF (BV.ule 32 55296 (A "mem" (V "sp")) &&? BV.ule 32 (A "mem" (V "sp")) 56319) (
      WHEN (BV.ult 64 (V "input_len") 12 ||? !? (BV.eq 32 (A "mem" (V "input" + 6)) 92) ||? !? (BV.eq 32 (A "mem" (V "input" + 7)) 117)) (
        RETURN 2) ;;
      "ok" ::= CALL "prv_parse_hex4" [V "input" + 8, V "sp" + 1] ;;
      WHEN (BV.eq 32 (V "ok") 0 ||? BV.ult 32 (A "mem" (V "sp" + 1)) 56320 ||? BV.ult 32 57343 (A "mem" (V "sp" + 1))) (
        RETURN 2) ;;
      "mem"⟦V "sp"⟧ ::= BV.add 32 (BV.add 32 65536 (BV.shl 32 (BV.sub 32 (A "mem" (V "sp")) 55296) 10)) (BV.sub 32 (A "mem" (V "sp" + 1)) 56320) ;;
      "mem"⟦V "consumed"⟧ ::= BV.lit 64 12) (
      WHEN (BV.ule 32 56320 (A "mem" (V "sp")) &&? BV.ule 32 (A "mem" (V "sp")) 57343) (
        RETURN 2)) ;;
    "n" ::= CALL "lwjson_utils_utf8_encode" [A "mem" (V "sp"), V "output"] ;;
    "mem"⟦V "written"⟧ ::= V "n" ;;
    RETURN 0) ;;
  "idx" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "idx") 8) (
    WHEN (BV.eq 32 (A "mem" (V "input" + 1)) (A "escape_map" (2 * V "idx" + 1))) (
      "mem"⟦V "output"⟧ ::= A "escape_map" (2 * V "idx") ;;
      "mem"⟦V "consumed"⟧ ::= BV.lit 64 2 ;;
      "mem"⟦V "written"⟧ ::= BV.lit 64 1 ;;
      RETURN 0) ;;
    "idx" ::= BV.add 64 (V "idx") 1) ;;
  RETURN 2

/-- lwjson_utils.c:225-270. One escape sequence at `input` (`input_len` characters available) into `output` (at least 4 bytes), with the characters consumed and the bytes written; `lwjsonOK`, or `lwjsonERRJSON` for an invalid or incomplete sequence, `lwjsonERRNULL` for a null pointer. -/
def lwjson_utils_unescape_seq : Proc :=
  proc ["input", "input_len", "output", "consumed", "written", "sp"] ["ok", "n", "idx"] lwjson_utils_unescape_seqBody

def lwjson_utils_unescape_stringBody : Cmd :=
  WHEN (V "input" ==? 0 ||? V "output" ==? 0 ||? V "bytes_written" ==? 0) (RETURN 8) ;;
  "mem"⟦V "bytes_written"⟧ ::= BV.lit 64 0 ;;
  "idx" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "idx") (V "input_len")) (
    IF (BV.eq 32 (A "mem" (V "input" + V "idx")) 92) (
      "res" ::= CALL "lwjson_utils_unescape_seq" [V "input" + V "idx", BV.sub 64 (V "input_len") (V "idx"), V "sp", V "sp" + 4, V "sp" + 5, V "sp" + 6] ;;
      WHEN (!? (BV.eq 32 (V "res") 0)) (RETURN (V "res"))) (
      "mem"⟦V "sp"⟧ ::= A "mem" (V "input" + V "idx") ;;
      "mem"⟦V "sp" + 4⟧ ::= BV.lit 64 1 ;;
      "mem"⟦V "sp" + 5⟧ ::= BV.lit 64 1) ;;
    WHEN (BV.ult 64 (BV.sub 64 (V "output_capacity") (A "mem" (V "bytes_written"))) (A "mem" (V "sp" + 5))) (
      RETURN 10) ;;
    CALL "memcpy" [V "output" + A "mem" (V "bytes_written"), V "sp", A "mem" (V "sp" + 5)] ;;
    "mem"⟦V "bytes_written"⟧ ::= BV.add 64 (A "mem" (V "bytes_written")) (A "mem" (V "sp" + 5)) ;;
    "idx" ::= BV.add 64 (V "idx") (A "mem" (V "sp" + 4))) ;;
  RETURN 0

/-- lwjson_utils.c:282-316. The JSON string body of `input_len` characters at `input`, unescaped into `output` (`output_capacity` bytes), its length at `bytes_written`; `lwjsonOK`, `lwjsonERRBUF` when the output does not fit (what fits stays written), the error of the first invalid escape sequence, or `lwjsonERRNULL`. -/
def lwjson_utils_unescape_string : Proc :=
  proc ["input", "input_len", "output", "output_capacity", "bytes_written", "sp"] ["res", "idx"] lwjson_utils_unescape_stringBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("prv_hex_val", prv_hex_val),
  ("prv_parse_hex4", prv_parse_hex4),
  ("lwjson_utils_utf8_encode", lwjson_utils_utf8_encode),
  ("lwjson_utils_unescape_seq", lwjson_utils_unescape_seq),
  ("lwjson_utils_unescape_string", lwjson_utils_unescape_string),
  ("memcpy", Memory.memcpy)]

/-- The global scalars. -/
def ints : List GVar := ["mem_cap"]

/-- The global arrays and their sizes. -/
def arrays : List (GAVar × Expr) := [("mem", G "mem_cap"), ("escape_map", 16)]

/-- The library's globals and procedures, for well-formedness (`Wf.lean`): the
library has no driver, so there is no `main`. -/
def library : Program where
  ints := ints
  arrays := arrays
  procs := procs
  main := "main"

end LHL.Bench.Clib.Lwjson
