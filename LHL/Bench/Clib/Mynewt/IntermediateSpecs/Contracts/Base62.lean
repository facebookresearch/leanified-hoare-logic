-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Mynewt.Code
import LHL.Bench.Clib.Mynewt.IntermediateSpecs.Models.Base62

/-!
# Contracts of the base-62 encoder
-/

namespace LHL.Bench.Clib.Mynewt.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Memmove

/-- `memmove(dest, src, n)` of the C library on byte regions, overlapping
or not: -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [dest, src, n] =>
        FitsU 64 n ∧ RegionValid state dest n ∧ RegionValid state src n ∧
          ByteString (region state src n)
    | _ => False
  post := fun args state final =>
    match args with
    | [dest, src, n] => final = withMemory state (writeBlock (memory state) dest (region state src n))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Memmove

namespace Encode62

/-- base62.c:107-114. `encode_62(ordinal)` for a base-62 digit: its
character. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [ordinal] => 0 ≤ ordinal ∧ ordinal < 62
    | _ => False
  post := fun args state result final =>
    match args with
    | [ordinal] => result = base62Alphabet.getD ordinal.toNat 0 ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Encode62

namespace BaseNNormalize

/-- base62.c:34-49, with `decode_256`. `base_n_normalize(data, size,
normalized)`: -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [data, size, normalized] =>
        FitsU 64 size ∧ RegionValid state data size ∧ ByteString (region state data size) ∧
          RegionValid state normalized size ∧ Disjoint data size normalized size
    | _ => False
  post := fun args state result final =>
    match args with
    | [data, size, normalized] =>
        result = 0 ∧
          final = withMemory state (writeBlock (memory state) normalized (region state data size))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end BaseNNormalize

namespace BaseNEncode

/-- base62.c:51-105, from base 256 to base 62 (`base62_encode`'s instance).
`base_n_encode(data, data_size, encoded, encoded_size)`: on a null pointer
or a buffer of `*encoded_size < data_size` bytes, -2 and nothing written.
Otherwise, with `text` the base-62 text of the input: when it fits the
buffer, the buffer starts with it, `*encoded_size` is its length and the
result is 0; when it does not, `*encoded_size` is its length (as an
`unsigned int`) and the result is -3. The rest of the buffer (all of it on
-3) is scratch space of the division, left unspecified; nothing outside the
buffer and `*encoded_size` changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [data, dataSize, encoded, encodedSize] =>
        FitsU 32 dataSize ∧
          (encodedSize ≠ 0 → data ≠ 0 → encoded ≠ 0 →
            RegionValid state encodedSize 1 ∧ FitsU 32 (cell state encodedSize) ∧
              (dataSize ≤ cell state encodedSize →
                RegionValid state data dataSize ∧ ByteString (region state data dataSize) ∧
                  RegionValid state encoded (cell state encodedSize) ∧
                  PairwiseDisjoint
                    [(data, dataSize), (encoded, cell state encodedSize), (encodedSize, 1)]))
    | _ => False
  post := fun args state result final =>
    match args with
    | [data, dataSize, encoded, encodedSize] =>
        if encodedSize = 0 ∨ data = 0 ∨ encoded = 0 ∨ cell state encodedSize < dataSize then
          result = -2 ∧ final = state
        else
          let text := base62Text (region state data dataSize)
          let capacity := cell state encodedSize
          if (text.length : Int) ≤ capacity then
            result = 0 ∧ ∃ scratch : List Int, scratch.length = capacity.toNat - text.length ∧
              final = setCell
                (withMemory state (writeBlock (memory state) encoded (text ++ scratch)))
                encodedSize text.length
          else
            result = -3 ∧ ∃ scratch : List Int, scratch.length = capacity.toNat ∧
              final = setCell (withMemory state (writeBlock (memory state) encoded scratch))
                encodedSize (text.length % 2 ^ 32)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end BaseNEncode

end LHL.Bench.Clib.Mynewt.IntermediateSpecs
