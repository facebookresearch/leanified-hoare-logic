-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sodium.Code
import LHL.Bench.Clib.Sodium.IntermediateSpecs.Models.Common

/-!
# Contracts of the base64 codec

The character maps and `sodium_base64_encoded_len` are exact and change
nothing. `sodium_bin2base64` is exact on any byte string under its misuse
bounds: the text `Format.b64Encode`, then NULs to the end of the buffer.
`_sodium_base642bin_skip_padding` and `sodium_base642bin` are stated on their
success path with `ignore` (and `b64_end`) null and `bin_len` not null, the
only calls the round trip makes: `sodium_base642bin` on a text that
`Format.b64Decode` accepts, whose bytes fit, returns 0 and writes the bytes
and their count; its stack object `b64_pos` (one arena cell at `heap_top`)
is left holding `b64_len`, and `heap_top` is restored.
-/

namespace LHL.Bench.Clib.Sodium.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format
namespace ByteToChar

/-- codecs.c:117-124: the standard alphabet. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [value] => 0 ≤ value ∧ value < 64
    | _ => False
  post := fun args state result final =>
    match args with
    | [value] => result = b64Char false value ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ByteToChar

namespace ByteToUrlsafeChar

/-- codecs.c:139-146: the URL-safe alphabet. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [value] => 0 ≤ value ∧ value < 64
    | _ => False
  post := fun args state result final =>
    match args with
    | [value] => result = b64Char true value ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ByteToUrlsafeChar

namespace CharToByte

/-- codecs.c:126-137: the value of the low byte of `c_` (the `unsigned char`
conversion), `0xFF` off the alphabet. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [_] => True
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = b64Value false (BV.norm 8 c) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end CharToByte

namespace UrlsafeCharToByte

/-- codecs.c:148-159. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [_] => True
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = b64Value true (BV.norm 8 c) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end UrlsafeCharToByte

namespace CheckVariant

/-- codecs.c:165-171: no misuse on a documented variant. -/
def spec : VoidSpec where
  pre := fun args _ =>
    match args with
    | [variant] => ValidVariant variant
    | _ => False
  post := fun args state final =>
    match args with
    | [_] => final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end CheckVariant

namespace EncodedLen

/-- codecs.c:173-182: under the misuse bound of codecs.c:178, the value of
the macro `sodium_base64_ENCODED_LEN` as `TCB.lean` states it. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [binLen, variant] =>
        ValidVariant variant ∧ FitsSize binLen ∧ binLen / 3 ≤ (SIZE_MAX - 5) / 4
    | _ => False
  post := fun args state result final =>
    match args with
    | [binLen, variant] => result = encodedLenMacro binLen variant ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end EncodedLen

namespace Bin2base64

/-- codecs.c:184-248. The misuse tests of codecs.c:199 and 211 fail exactly
under the bound on `bin_len / 3` and `b64Length < b64_maxlen`. The whole
buffer is written: the text, then NULs. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [b64, b64Maxlen, bin, binLen, variant] =>
        ValidVariant variant ∧ FitsSize binLen ∧ binLen / 3 ≤ (SIZE_MAX - 5) / 4 ∧
          (b64Length variant binLen.toNat : Int) < b64Maxlen ∧ FitsSize b64Maxlen ∧
          RegionValid state bin binLen ∧ RegionValid state b64 b64Maxlen ∧
          Disjoint bin binLen b64 b64Maxlen ∧ ByteString (region state bin binLen)
    | _ => False
  post := fun args state result final =>
    match args with
    | [b64, b64Maxlen, bin, binLen, variant] =>
        result = b64 ∧
          final = withMemory state (writeBlock (memory state) b64
            (b64Encode variant (region state bin binLen) ++
              List.replicate (b64Maxlen.toNat - b64Length variant binLen.toNat) 0))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Bin2base64

namespace SkipPadding

/-- codecs.c:250-273, on the success path with `ignore` null: the
`padding_len` characters from `b64[*b64_pos_p]` are `=` and lie before
`b64_len`; `*b64_pos_p` moves past them and 0 is returned. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [b64, b64Len, posPtr, ignore, paddingLen] =>
        ignore = 0 ∧ FitsSize b64Len ∧ FitsSize paddingLen ∧ RegionValid state posPtr 1 ∧
          0 ≤ cell state posPtr ∧ cell state posPtr + paddingLen ≤ b64Len ∧
          RegionValid state (b64 + cell state posPtr) paddingLen ∧
          Disjoint posPtr 1 (b64 + cell state posPtr) paddingLen ∧
          ∀ offset, 0 ≤ offset → offset < paddingLen →
            cell state (b64 + cell state posPtr + offset) = 61
    | _ => False
  post := fun args state result final =>
    match args with
    | [_, _, posPtr, _, paddingLen] =>
        result = 0 ∧ final = setCell state posPtr (cell state posPtr + paddingLen)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end SkipPadding

namespace Base642bin

/-- codecs.c:275-343, on the success path: `ignore` and `b64_end` null,
`bin_len` not null, the `b64_len` characters at `b64` decode to `bytes`
(`Format.b64Decode`: a canonical text of the variant), at most `bin_maxlen`
of them. The arena has a cell for `b64_pos` at `heap_top`, above every buffer.
The bytes go to `bin`, their count to `*bin_len`, the arena cell is left
holding `b64_len`, and 0 is returned. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [bin, binMaxlen, b64, b64Len, ignore, binLenPtr, b64End, variant] =>
        ValidVariant variant ∧ ignore = 0 ∧ b64End = 0 ∧ 1 ≤ binLenPtr ∧
          FitsSize binMaxlen ∧ FitsSize b64Len ∧ ArenaRoom state 1 ∧
          RegionValid state b64 b64Len ∧ RegionValid state binLenPtr 1 ∧
          b64 + b64Len ≤ state.vars "heap_top" ∧ binLenPtr + 1 ≤ state.vars "heap_top" ∧
          ∃ bytes, b64Decode variant (region state b64 b64Len) = some bytes ∧
            (bytes.length : Int) ≤ binMaxlen ∧ RegionValid state bin bytes.length ∧
            bin + bytes.length ≤ state.vars "heap_top" ∧
            PairwiseDisjoint [(bin, bytes.length), (b64, b64Len), (binLenPtr, 1)]
    | _ => False
  post := fun args state result final =>
    match args with
    | [bin, _, b64, b64Len, _, binLenPtr, _, variant] =>
        ∃ bytes, b64Decode variant (region state b64 b64Len) = some bytes ∧ result = 0 ∧
          final = withMemory state
            (((writeBlock (memory state) bin bytes).set binLenPtr.toNat bytes.length).set
              (state.vars "heap_top").toNat b64Len)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Base642bin

end LHL.Bench.Clib.Sodium.IntermediateSpecs
