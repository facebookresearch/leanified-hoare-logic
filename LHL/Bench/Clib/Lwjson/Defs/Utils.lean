-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwjson.Code

/-
LwJSON's JSON string unescaping.

Source: One `Func` per C function, the same branches and constants: a
pointer is a cell offset into `mem`, one cell per `char`, `size_t` or
`uint32_t`, and the null pointer is 0; `size_t` values are 64-bit
(`BV _ 64`), `int`, `uint32_t` and the result codes 32-bit, every one kept
as its bit pattern, and a store to a `char` is `BV.cast 8`.

Deviations:

  * A `char` (signed on the usual targets) is held as its byte, 0 to 255:
    every comparison of a `char` here is with a character or a range of
    characters below 128, where the signed and the unsigned readings agree.
  * The function-local addressed objects live in `mem`, from a stack
    pointer `sp` that each function with such objects takes as an extra last
    parameter (C's stack pointer made explicit): `seq_out[4]`, `consumed`
    and `written` of `lwjson_utils_unescape_string` are the cells `sp` to
    `sp + 3`, `sp + 4` and `sp + 5`, and its callee gets `sp + 6`;
    `code_point` and `low_surrogate` of `lwjson_utils_unescape_seq` are
    `sp` and `sp + 1`. Every C use of these variables reads or writes the
    cell. Their contents start as whatever the cells held, as C's
    indeterminate values do.
  * `static const char escape_map[][2]` is an array of its own,
    `escape_map`, eight rows of two cells (`escapeMap` below, the
    initializer of lwjson_utils.c:42-51), which the contracts' preconditions
    state; `ESCAPE_CHARS_COUNT` is 8.
  * `LWJSON_MEMCPY` is the call `memcpy`, the C library's, transcribed as
    `CLib/Memory.lean`'s byte copy; its result, unused, is dropped (a void
    function of the table).
  * A condition that calls `prv_parse_hex4` (lwjson_utils.c:239, 246) has
    the call made beforehand into the local `ok`, under the operands of
    `||` before it, as C evaluates them; the operands after it are tested
    after the call.
  `idx += consumed` reads `consumed` after the body.
  * `prv_hex_val` and `prv_parse_hex4` are `static`: functions of the table
    under their C names.
-/

namespace LHL.Bench.Clib.Lwjson.Utils

open LHL LHL.Bench.Clib
/-- The initializer of `escape_map` (lwjson_utils.c:42-51), row by row: the
character, then the second character of its escape sequence. -/
def escapeMap : List Int :=
  [34, 34, 47, 47, 92, 92, 8, 98, 12, 102, 10, 110, 13, 114, 9, 116]

end LHL.Bench.Clib.Lwjson.Utils
