-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Libuv.Code
import LHL.Bench.Clib.Libuv.IntermediateSpecs.Models.Idna

/-!
# Contracts of the WTF-16 length functions
-/

namespace LHL.Bench.Clib.Libuv.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace GetSurrogateValue

/-- idna.c:412-424. `uv__get_surrogate_value(w_source_ptr, w_source_len)`:
the unit at `w_source_ptr` is read; when it is a high surrogate and
`w_source_len` is not 1, the next one is read too, and a low surrogate there
makes the pair's code point. Otherwise the result is the unit itself.
Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [w, len] =>
        FitsS 64 len ∧ RegionValid state w 1 ∧ FitsU 16 (cell state w) ∧
          (isHigh (cell state w) = true → len ≠ 1 →
            RegionValid state w 2 ∧ FitsU 16 (cell state (w + 1)))
    | _ => False
  post := fun args state result final =>
    match args with
    | [w, len] =>
        result = (if isHigh (cell state w) && decide (len ≠ 1) && isLow (cell state (w + 1))
          then pairCodePoint (cell state w) (cell state (w + 1)) else cell state w) ∧
        final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end GetSurrogateValue

namespace Utf16LengthAsWtf8

/-- idna.c:427-457. `uv_utf16_length_as_wtf8(w_source_ptr, w_source_len)`
on a `ssize_t` count: the length of the WTF-8 form of the `w_source_len`
units at `w_source_ptr`, or, when `w_source_len` is negative, of the units
before the first 0 (`U16String`). The sum is a `size_t`, reduced modulo
`2^64`. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [w, len] =>
        FitsS 64 len ∧
          (0 ≤ len → RegionValid state w len ∧ Unsigned 16 (region state w len)) ∧
          (len < 0 → ∃ n, U16String state w n)
    | _ => False
  post := fun args state result final =>
    match args with
    | [w, len] =>
        (0 ≤ len → result = wtf8Len (region state w len) % 2 ^ 64) ∧
        (len < 0 → ∀ n, U16String state w n → result = wtf8Len (region state w n) % 2 ^ 64) ∧
        final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Utf16LengthAsWtf8

end LHL.Bench.Clib.Libuv.IntermediateSpecs
