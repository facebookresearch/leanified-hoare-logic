-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Libuv.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The WTF-16 model

WTF-16 (the WTF-8 specification, <https://simonsapin.github.io/wtf-8/>,
section 4) is UTF-16 in which unpaired surrogates are allowed: a high
surrogate (`0xD800`-`0xDBFF`) immediately followed by a low one
(`0xDC00`-`0xDFFF`) is one supplementary code point
`0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)`, and every other unit,
a lone surrogate included, is the code point of its value. WTF-8 encodes a
code point below `0x80` in one byte, below `0x800` in two, below `0x10000`
(lone surrogates included) in three, and the rest in four.
-/

namespace LHL.Bench.Clib.Libuv.IntermediateSpecs

open LHL LHL.Bench.Clib LHL.Bench.Clib.Hard
def isHigh (u : Int) : Bool := decide (0xD800 ≤ u ∧ u ≤ 0xDBFF)

def isLow (u : Int) : Bool := decide (0xDC00 ≤ u ∧ u ≤ 0xDFFF)

/-- The supplementary code point of a surrogate pair. -/
def pairCodePoint (hi lo : Int) : Int := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

/-- The code points of a WTF-16 sequence, pairs combined greedily from the
left. -/
def decodeWtf16 : List Int → List Int
  | u :: l :: rest =>
      if isHigh u && isLow l then pairCodePoint u l :: decodeWtf16 rest
      else u :: decodeWtf16 (l :: rest)
  | [u] => [u]
  | [] => []

/-- The number of bytes of the WTF-8 encoding of a code point. -/
def wtf8Length (cp : Int) : Int :=
  if cp < 0x80 then 1 else if cp < 0x800 then 2 else if cp < 0x10000 then 3 else 4

/-- The length in bytes of the WTF-8 form of a WTF-16 sequence. -/
def wtf8Len (units : List Int) : Int := ((decodeWtf16 units).map wtf8Length).sum

/-- `s` points to a 0-terminated string of `n` `uint16_t` units: the `n`
cells from `s` are non-zero units, the next one is 0, all in memory. -/
def U16String (state : Globals) (s n : Int) : Prop :=
  0 ≤ s ∧ 0 ≤ n ∧ s + n < (memory state).length ∧
    Unsigned 16 (region state s n) ∧
    (∀ k, 0 ≤ k → k < n → cell state (s + k) ≠ 0) ∧ cell state (s + n) = 0

end LHL.Bench.Clib.Libuv.IntermediateSpecs
