/-
  SPDX-License-Identifier: ISC

  libuv 1.53.0.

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

namespace LHL.Bench.Clib.Libuv

def uv__get_surrogate_valueBody : Cmd :=
  "u" ::= A "mem" (V "w_source_ptr") ;;
  WHEN (BV.ule 32 55296 (V "u") &&? BV.ule 32 (V "u") 56319 &&? !? (BV.eq 64 (V "w_source_len") 1)) (
    "next" ::= A "mem" (V "w_source_ptr" + 1) ;;
    WHEN (BV.ule 32 56320 (V "next") &&? BV.ule 32 (V "next") 57343) (
      RETURN (BV.add 32 (BV.add 32 65536 (BV.shl 32 (BV.sub 32 (V "u") 55296) 10)) (BV.sub 32 (V "next") 56320)))) ;;
  RETURN (V "u")

/-- idna.c:412-424. The code point at `w_source_ptr`: a high surrogate followed by a low one (not past a count of 1) combined, any other unit as is. -/
def uv__get_surrogate_value : Proc :=
  proc ["w_source_ptr", "w_source_len"] ["u", "next"] uv__get_surrogate_valueBody

def uv_utf16_length_as_wtf8Body : Cmd :=
  "target_len" ::= BV.lit 64 0 ;;
  "go" ::= 1 ;;
  WHILE (V "go" !=? 0 &&? !? (BV.eq 64 (V "w_source_len") 0)) (
    "code_point" ::= CALL "uv__get_surrogate_value" [V "w_source_ptr", V "w_source_len"] ;;
    ASSERT (BV.sle 32 0 (V "code_point")) ;;
    IF (BV.slt 64 (V "w_source_len") 0 &&? BV.eq 32 (V "code_point") 0) (
      "go" ::= 0) (
      IF (BV.slt 32 (V "code_point") 128) (
        "target_len" ::= BV.add 64 (V "target_len") 1) (
        IF (BV.slt 32 (V "code_point") 2048) (
          "target_len" ::= BV.add 64 (V "target_len") 2) (
          IF (BV.slt 32 (V "code_point") 65536) (
            "target_len" ::= BV.add 64 (V "target_len") 3) (
            "target_len" ::= BV.add 64 (V "target_len") 4 ;;
            "w_source_ptr" ::= V "w_source_ptr" + 1 ;;
            WHEN (BV.slt 64 0 (V "w_source_len")) (
              "w_source_len" ::= BV.sub 64 (V "w_source_len") 1)))) ;;
      "w_source_ptr" ::= V "w_source_ptr" + 1 ;;
      WHEN (BV.slt 64 0 (V "w_source_len")) (
        "w_source_len" ::= BV.sub 64 (V "w_source_len") 1))) ;;
  RETURN (V "target_len")

/-- idna.c:427-457. The length in bytes of the WTF-8 form of the WTF-16 string at `w_source_ptr`: `w_source_len` units, or up to the first 0 when `w_source_len` is negative. -/
def uv_utf16_length_as_wtf8 : Proc :=
  proc ["w_source_ptr", "w_source_len"] ["target_len", "code_point", "go"] uv_utf16_length_as_wtf8Body

/-- The library's procedures, by C name. -/
def procs : List (PName × Proc) := [
  ("uv__get_surrogate_value", uv__get_surrogate_value),
  ("uv_utf16_length_as_wtf8", uv_utf16_length_as_wtf8)]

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

end LHL.Bench.Clib.Libuv
