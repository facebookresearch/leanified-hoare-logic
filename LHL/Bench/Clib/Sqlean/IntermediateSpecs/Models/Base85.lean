-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sqlean.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The Ascii85 decoding model

Ascii85 (Adobe PostScript Language Reference, section 3.13.3, "ASCII85Decode
filter", without its `<~ ~>` delimiters and with no white space): the text
is a sequence of groups; `z` alone is four zero bytes; otherwise five
characters `!`..`u` are the base-85 digits (`c - 33`) of a 32-bit tuple,
most significant first, which is four bytes, big-endian; a final group of
`n` characters, `2 ≤ n ≤ 4`, is padded with `u` (84) and gives its first
`n - 1` bytes. A group of one character, a character outside `!`..`u` in a
group (a `z` inside a group among them), or a tuple of `2^32` or more is an
error.

`ascii85Decode` gives the bytes of the groups before the first error and
whether there was none: `base85_decode` stops at an error with those bytes
already written.
-/

namespace LHL.Bench.Clib.Sqlean.IntermediateSpecs

/-- The base-85 digit of a character `!`..`u`. -/
def a85Digit (c : Int) : Option Int := if 33 ≤ c ∧ c ≤ 117 then some (c - 33) else none

/-- The bytes of a group of two to five characters, or `none` when a
character is no digit or the tuple does not fit 32 bits. -/
def a85Group (chars : List Int) : Option (List Int) :=
  match chars.mapM a85Digit with
  | none => none
  | some digits =>
      let tuple := (digits ++ List.replicate (5 - digits.length) 84).foldl
        (fun acc d => acc * 85 + d) 0
      if 2 ^ 32 ≤ tuple then none
      else some (((List.range 4).map (fun k => tuple / 256 ^ (3 - k) % 256)).take
        (chars.length - 1))

/-- The decoded bytes of the groups before the first error, and whether the
whole text decodes. -/
def ascii85Decode (text : List Int) : List Int × Bool :=
  match text with
  | [] => ([], true)
  | c :: rest =>
      if c = 122 then
        let (out, ok) := ascii85Decode rest
        ([0, 0, 0, 0] ++ out, ok)
      else if rest = [] then ([], false)
      else
        match a85Group ((c :: rest).take 5) with
        | none => ([], false)
        | some bytes =>
            let (out, ok) := ascii85Decode ((c :: rest).drop 5)
            (bytes ++ out, ok)
termination_by text.length
decreasing_by all_goals (simp; try omega)

end LHL.Bench.Clib.Sqlean.IntermediateSpecs
