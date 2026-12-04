-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sodium.Code
import LHL.Bench.Clib.Sodium.IntermediateSpecs.Models.Common

/-!
# Contracts of the hexadecimal codec

`sodium_bin2hex` is exact on any byte string under its misuse bound.
`sodium_hex2bin` is stated on its success path with `ignore` and `hex_end`
null and `bin_len` not null, the only calls the round trip makes: on a text
that `Format.hexDecode` accepts, whose bytes fit, it returns 0 and writes the
bytes and their count. It writes nothing else (`errno` is not touched on that
path).
-/

namespace LHL.Bench.Clib.Sodium.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Sodium.TCB LHL.Bench.Clib.Sodium.Format
namespace Bin2hex

/-- codecs.c:14-39. The misuse test of codecs.c:23 fails exactly when
`bin_len < SIZE_MAX / 2` and `2 bin_len < hex_maxlen`. The text, two digits
per byte, and its NUL are written; the rest of the buffer is left alone. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [hex, hexMaxlen, bin, binLen] =>
        0 ≤ binLen ∧ binLen < SIZE_MAX / 2 ∧ 2 * binLen < hexMaxlen ∧ FitsSize hexMaxlen ∧
          RegionValid state bin binLen ∧ RegionValid state hex (2 * binLen + 1) ∧
          Disjoint bin binLen hex (2 * binLen + 1) ∧ ByteString (region state bin binLen)
    | _ => False
  post := fun args state result final =>
    match args with
    | [hex, _, bin, binLen] =>
        result = hex ∧
          final = withMemory state
            (writeBlock (memory state) hex (hexEncode (region state bin binLen) ++ [0]))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Bin2hex

namespace Hex2bin

/-- codecs.c:41-102, on the success path: `ignore` and `hex_end` null,
`bin_len` not null, the `hex_len` characters at `hex` decode to `bytes`, at
most `bin_maxlen` of them. The bytes go to `bin`, their count to
`*bin_len`, and 0 is returned. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [bin, binMaxlen, hex, hexLen, ignore, binLenPtr, hexEnd] =>
        ignore = 0 ∧ hexEnd = 0 ∧ 1 ≤ binLenPtr ∧ FitsSize binMaxlen ∧ FitsSize hexLen ∧
          RegionValid state hex hexLen ∧ RegionValid state binLenPtr 1 ∧
          ∃ bytes, hexDecode (region state hex hexLen) = some bytes ∧
            (bytes.length : Int) ≤ binMaxlen ∧ RegionValid state bin bytes.length ∧
            PairwiseDisjoint [(bin, bytes.length), (hex, hexLen), (binLenPtr, 1)]
    | _ => False
  post := fun args state result final =>
    match args with
    | [bin, _, hex, hexLen, _, binLenPtr, _] =>
        ∃ bytes, hexDecode (region state hex hexLen) = some bytes ∧ result = 0 ∧
          final = withMemory state
            ((writeBlock (memory state) bin bytes).set binLenPtr.toNat bytes.length)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Hex2bin

end LHL.Bench.Clib.Sodium.IntermediateSpecs
