/-
  SPDX-License-Identifier: Apache-2.0

  Apache Mynewt Core (1.15.0).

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

namespace LHL.Bench.Clib.Mynewt

def encode_62Body : Cmd :=
  IF (BV.ult 32 (V "ordinal") 10) (
    RETURN (BV.cast 8 (48 + V "ordinal"))) (
    IF (BV.ult 32 (V "ordinal") 36) (
      RETURN (BV.cast 8 (55 + V "ordinal"))) (
      RETURN (BV.cast 8 (61 + V "ordinal"))))

/-- base62.c:107-114. The base-62 digit character of `ordinal` (`0-9A-Za-z`). -/
def encode_62 : Proc :=
  proc ["ordinal"] [] encode_62Body

def base_n_normalizeBody : Cmd :=
  "i" ::= BV.lit 64 0 ;;
  WHILE (BV.ult 64 (V "i") (V "size")) (
    "symbol_ordinal_number" ::= A "mem" (V "data" + V "i") ;;
    WHEN (BV.slt 32 (V "symbol_ordinal_number") 0) (RETURN (-1)) ;;
    "mem"⟦V "normalized" + V "i"⟧ ::= BV.cast 8 (V "symbol_ordinal_number") ;;
    "i" ::= BV.add 64 (V "i") 1) ;;
  RETURN 0

/-- base62.c:34-49, with `decode_256`. Copies the `size` bytes at `data` to `normalized` (their ordinals) and returns 0. -/
def base_n_normalize : Proc :=
  proc ["data", "size", "normalized"] ["i", "symbol_ordinal_number"] base_n_normalizeBody

def base_n_encodeBody : Cmd :=
  "extra_bytes_needed" ::= BV.lit 64 0 ;;
  WHEN (V "encoded_size" ==? 0 ||? V "data" ==? 0 ||? V "encoded" ==? 0 ||? BV.ult 32 (A "mem" (V "encoded_size")) (V "data_size")) (
    RETURN (-2)) ;;
  "r" ::= CALL "base_n_normalize" [V "data", V "data_size", V "encoded"] ;;
  WHEN (V "r" !=? 0) (RETURN (-1)) ;;
  "limit" ::= V "encoded" + A "mem" (V "encoded_size") ;;
  "result" ::= V "limit" ;;
  "dividend_size" ::= V "data_size" ;;
  WHILE (!? (BV.eq 64 (V "dividend_size") 0)) (
    "reminder" ::= BV.lit 64 0 ;;
    "dividend" ::= V "encoded" ;;
    "quotient" ::= V "encoded" ;;
    "i" ::= BV.lit 64 0 ;;
    WHILE (BV.ult 64 (V "i") (V "dividend_size")) (
      "accumulator" ::= BV.add 64 (A "mem" (V "dividend")) (BV.mul 64 (V "reminder") 256) ;;
      "dividend" ::= V "dividend" + 1 ;;
      "reminder" ::= BV.urem 64 (V "accumulator") 62 ;;
      "mem"⟦V "quotient"⟧ ::= BV.cast 8 (BV.udiv 64 (V "accumulator") 62) ;;
      WHEN (A "mem" (V "quotient") !=? 0 ||? V "quotient" !=? V "encoded") (
        "quotient" ::= V "quotient" + 1) ;;
      "i" ::= BV.add 64 (V "i") 1) ;;
    IF (V "quotient" <? V "result") (
      "result" ::= V "result" - 1 ;;
      "symbol" ::= CALL "encode_62" [BV.cast 32 (V "reminder")] ;;
      "mem"⟦V "result"⟧ ::= V "symbol") (
      "extra_bytes_needed" ::= BV.add 64 (V "extra_bytes_needed") 1) ;;
    "dividend_size" ::= V "quotient" - V "encoded") ;;
  "mem"⟦V "encoded_size"⟧ ::= BV.cast 32 (V "limit" - V "result" + V "extra_bytes_needed") ;;
  WHEN (BV.eq 64 (V "extra_bytes_needed") 0) (
    CALL "memmove" [V "encoded", V "result", A "mem" (V "encoded_size")]) ;;
  IF (!? (BV.eq 64 (V "extra_bytes_needed") 0)) (RETURN (-3)) (RETURN 0)

/-- base62.c:51-105, from base 256 to base 62. Writes the base-62 text of the `data_size` bytes at `data` (a big-endian number) into `encoded`, whose size is `*encoded_size`, and its length into `*encoded_size`; returns 0, or -3 when the buffer is too small (`*encoded_size` then the size needed), or -2 on a null pointer or a buffer smaller than the input. -/
def base_n_encode : Proc :=
  proc ["data", "data_size", "encoded", "encoded_size"] ["i", "dividend", "quotient", "dividend_size", "reminder", "accumulator", "limit", "result", "extra_bytes_needed", "r", "symbol"] base_n_encodeBody

def bit_set_get_bitsBody : Cmd :=
  "dst_bytes" ::= V "dst_bits" ;;
  "start_byte" ::= BV.ashr 32 (V "start_bit") 3 ;;
  "bytes" ::= V "bit_set" + V "start_byte" ;;
  "start_bit" ::= BV.sub 32 (V "start_bit") (BV.shl 32 (V "start_byte") 3) ;;
  "bits" ::= BV.lit 32 0 ;;
  "dst_bit_offset" ::= BV.lit 32 0 ;;
  "dst_bit_count" ::= BV.lit 32 0 ;;
  WHILE (BV.slt 32 0 (V "dst_bit_count") ||? BV.slt 32 0 (V "bit_count")) (
    WHEN (!? (BV.eq 32 (V "bit_count") 0)) (
      IF (BV.slt 32 (V "bit_count") (BV.sub 32 8 (V "start_bit"))) (
        "n" ::= V "bit_count") (
        "n" ::= BV.sub 32 8 (V "start_bit")) ;;
      "bits" ::= BV.bor 32 (V "bits") (BV.shl 32 (BV.lshr 32 (A "mem" (V "bytes")) (V "start_bit")) (V "dst_bit_offset")) ;;
      "bytes" ::= V "bytes" + 1 ;;
      WHEN (!? (BV.eq 32 (V "start_bit") 0)) (
        "dst_bit_offset" ::= BV.sub 32 8 (V "start_bit") ;;
        "start_bit" ::= BV.lit 32 0) ;;
      "dst_bit_count" ::= BV.add 32 (V "dst_bit_count") (V "n") ;;
      "bit_count" ::= BV.sub 32 (V "bit_count") (V "n")) ;;
    WHEN (BV.sle 32 (V "bit_count") 0 ||? BV.sle 32 8 (V "dst_bit_count")) (
      IF (BV.slt 32 (V "dst_bit_count") 8) (
        "mask" ::= BV.cast 8 (BV.sub 32 (BV.shl 32 1 (V "dst_bit_count")) 1) ;;
        "bits" ::= BV.band 32 (V "bits") (BV.sub 32 (BV.shl 32 1 (V "dst_bit_count")) 1) ;;
        "mem"⟦V "dst_bytes"⟧ ::= BV.cast 8 (BV.bor 32 (BV.band 32 (A "mem" (V "dst_bytes")) (BV.compl 32 (V "mask"))) (BV.band 32 (V "bits") (V "mask")))) (
        "mem"⟦V "dst_bytes"⟧ ::= BV.cast 8 (V "bits") ;;
        "dst_bytes" ::= V "dst_bytes" + 1) ;;
      "dst_bit_count" ::= BV.sub 32 (V "dst_bit_count") 8 ;;
      "bits" ::= BV.lshr 32 (V "bits") 8))

/-- bit_set.c:48-82. Copies the `bit_count` bits of the bit set at `bit_set` from bit `start_bit` on (bit `k` is bit `k mod 8` of byte `k / 8`) to the bits from 0 on of `dst_bits`, in the same order; the high bits of a last partial destination byte are kept. -/
def bit_set_get_bits : Proc :=
  proc ["bit_set", "start_bit", "bit_count", "dst_bits"] ["dst_bytes", "start_byte", "bytes", "bits", "dst_bit_offset", "dst_bit_count", "n", "mask"] bit_set_get_bitsBody

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("memmove", Memory.memmove),
  ("encode_62", encode_62),
  ("base_n_normalize", base_n_normalize),
  ("base_n_encode", base_n_encode),
  ("bit_set_get_bits", bit_set_get_bits)]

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

end LHL.Bench.Clib.Mynewt
