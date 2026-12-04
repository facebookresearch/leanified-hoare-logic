-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwjson.Code
import LHL.Bench.Clib.Lwjson.IntermediateSpecs.Models.Utils

/-!
# Contracts of the JSON unescaping functions

The functions with addressed locals take the stack pointer `sp` as a last
parameter (`Code/Utils.lean`): their contracts require the stack cells they
use valid and apart from everything else, and leave them holding
unspecified values (`junk`), as a C stack frame is after its return.
-/

namespace LHL.Bench.Clib.Lwjson.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace HexVal

/-- lwjson_utils.c:149-159. `prv_hex_val(chr)` on a `char` (its byte): the
value of a hexadecimal digit, else -1 (as an `int`'s bit pattern). Nothing
changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => FitsU 8 c
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = hexValResult c ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end HexVal

namespace ParseHex4

/-- lwjson_utils.c:167-178. `prv_parse_hex4(input, value)` on 4 characters
at `input` (the C's stated requirement) and a `uint32_t` cell `value` apart
from them: the result is 1 when the four are hexadecimal digits, 0
otherwise, and `*value` is the value of the digits before the first other
character (all four when there is none). Nothing else changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [input, value] =>
        RegionValid state input 4 ∧ ByteString (region state input 4) ∧
          RegionValid state value 1 ∧ Disjoint value 1 input 4
    | _ => False
  post := fun args state result final =>
    match args with
    | [input, value] =>
        result = (if (hex4 (region state input 4)).isSome then 1 else 0) ∧
        final = setCell state value (hexPrefixValue (region state input 4))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ParseHex4

namespace Utf8Encode

/-- lwjson_utils.c:186-208. `lwjson_utils_utf8_encode(code_point, output)`
on a `uint32_t`: the UTF-8 encoding of `code_point` is written at `output`
and its length returned (0, nothing written, above `0x10FFFF`). Nothing
else changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [cp, output] => FitsU 32 cp ∧ RegionValid state output (utf8Encode cp).length
    | _ => False
  post := fun args state result final =>
    match args with
    | [cp, output] =>
        result = (utf8Encode cp).length ∧
        final = withMemory state (writeBlock (memory state) output (utf8Encode cp))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Utf8Encode

namespace UnescapeSeq

/-- lwjson_utils.c:225-270. `lwjson_utils_unescape_seq(input, input_len,
output, consumed, written)` with the stack pointer `sp` (2 cells), on a
`size_t` count, `escape_map` as C initializes it: with a null pointer, the
result is `lwjsonERRNULL` (8) and nothing changes. Otherwise, of the
characters at `input` (at most 12 are read) and 4 bytes at `output` (the
C's stated requirement), all apart: when they start with a valid escape
sequence (`jsonEscape`), its bytes are written at `output`, the characters
it takes at `consumed`, the number of bytes at `written`, and the result is
`lwjsonOK` (0); otherwise the result is `lwjsonERRJSON` (2) and nothing is
written, except 6 at `consumed` when the sequence starts with `\u` and four
hexadecimal digits. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [input, len, output, consumed, written, sp] =>
        FitsU 64 len ∧ state.arrs "escape_map" = Utils.escapeMap ∧
          (input ≠ 0 ∧ output ≠ 0 ∧ consumed ≠ 0 ∧ written ≠ 0 →
            RegionValid state input (min len 12) ∧ ByteString (region state input (min len 12)) ∧
            RegionValid state output 4 ∧ RegionValid state consumed 1 ∧
            RegionValid state written 1 ∧ RegionValid state sp 2 ∧
            PairwiseDisjoint [(input, min len 12), (output, 4), (consumed, 1), (written, 1), (sp, 2)])
    | _ => False
  post := fun args state result final =>
    match args with
    | [input, len, output, consumed, written, sp] =>
        if input = 0 ∨ output = 0 ∨ consumed = 0 ∨ written = 0 then result = 8 ∧ final = state
        else
          match jsonEscape (region state input (min len 12)) with
          | some (n, bytes) =>
              result = 0 ∧ ∃ junk : List Int, junk.length = 2 ∧
                final = withMemory state
                  (writeBlock (((writeBlock (memory state) output bytes).set consumed.toNat n).set
                    written.toNat bytes.length) sp junk)
          | none =>
              result = 2 ∧ ∃ junk : List Int, junk.length = 2 ∧
                final = withMemory state
                  (writeBlock (if startsWithUHex4 (region state input (min len 12)) then
                    (memory state).set consumed.toNat 6 else memory state) sp junk)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end UnescapeSeq

namespace UnescapeString

/-- lwjson_utils.c:282-316. `lwjson_utils_unescape_string(input, input_len,
output, output_capacity, bytes_written)` with the stack pointer `sp` (8
cells, not the null pointer), on `size_t` counts, `escape_map` as C
initializes it: with a null pointer, the result is `lwjsonERRNULL` (8) and
nothing changes. Otherwise, of `input_len` characters at `input`,
`output_capacity` bytes at `output` and a `size_t` cell `bytes_written`,
all apart: the pieces the string body stands for (`unescapePieces`, up to
its end or its first invalid escape sequence) are written at `output` as
long as they fit, their total length at `bytes_written`; the result is
`lwjsonERRBUF` (10) when a piece does not fit, else `lwjsonERRJSON` (2) when
an escape sequence is invalid, else `lwjsonOK` (0). -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [input, len, output, cap, bw, sp] =>
        FitsU 64 len ∧ FitsU 64 cap ∧ state.arrs "escape_map" = Utils.escapeMap ∧
          (input ≠ 0 ∧ output ≠ 0 ∧ bw ≠ 0 →
            RegionValid state input len ∧ ByteString (region state input len) ∧
            RegionValid state output cap ∧ RegionValid state bw 1 ∧
            0 < sp ∧ RegionValid state sp 8 ∧
            PairwiseDisjoint [(input, len), (output, cap), (bw, 1), (sp, 8)])
    | _ => False
  post := fun args state result final =>
    match args with
    | [input, len, output, cap, bw, sp] =>
        if input = 0 ∨ output = 0 ∨ bw = 0 then result = 8 ∧ final = state
        else
          let pieces := (unescapePieces (region state input len)).1
          let ok := (unescapePieces (region state input len)).2
          let fit := fitPrefix cap pieces
          result = (if fit.length < pieces.length then 10 else if ok then 0 else 2) ∧
          ∃ junk : List Int, junk.length = 8 ∧
            final = withMemory state
              (writeBlock ((writeBlock (memory state) output fit.flatten).set bw.toNat
                fit.flatten.length) sp junk)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end UnescapeString

namespace Memcpy

/-- lwjson_opt.h:98-100, `memcpy(dest, src, n)` on a `size_t` count and
two regions of `n` cells apart (the C library's requirement), the source
bytes: the source is copied to the destination. Nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, src, n] =>
        FitsU 64 n ∧ RegionValid state dest n ∧ RegionValid state src n ∧
          ByteString (region state src n) ∧ Disjoint dest n src n
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, src, n] => final = withMemory state (writeBlock (memory state) dest (region state src n))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Memcpy

end LHL.Bench.Clib.Lwjson.IntermediateSpecs
