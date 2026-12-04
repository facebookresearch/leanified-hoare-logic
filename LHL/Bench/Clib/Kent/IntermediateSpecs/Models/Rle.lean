-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Kent.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The run-length encoding model

kent's RLE format (`rle.c`, `rleUncompress`): a sequence of records, each a
signed count byte `c` followed by data: `c > 0` is a literal run, the next
`c` bytes as they are; `c < 0` is a repeat, the next byte `-c` times. Bytes
are their patterns `0..255`, so a count `-r` is the byte `256 - r`.

`rleEncode` is the greedy encoder `rleCompress` implements: from each
position it takes the run of bytes equal to the current one, at most 127
long (`leadingRun`); a run of three or more becomes a repeat, after the
pending literal bytes, which go out in chunks of at most 127, each after its
length (`literalChunks`); a shorter run joins the pending literal bytes,
whole (so a run of two is never split), and what is pending at the end goes
out last. `rleDecode` reads the format; `rleDecode (rleEncode x) = x` is a
property of the models, not a contract.
-/

namespace LHL.Bench.Clib.Kent.IntermediateSpecs

/-- The number of leading elements of `bytes` equal to its first (0 for the
empty list). -/
def leadingRun (bytes : List Int) : Nat :=
  match bytes with
  | [] => 0
  | b :: _ => (bytes.takeWhile (· == b)).length

/-- Literal bytes as records of at most 127 bytes, each after its length. -/
def literalChunks (bytes : List Int) : List Int :=
  if _h : bytes = [] then []
  else ((min bytes.length 127 : Nat) : Int) :: (bytes.take 127 ++ literalChunks (bytes.drop 127))
termination_by bytes.length
decreasing_by
  have : bytes.length ≠ 0 := by simpa using _h
  simp only [List.length_drop]
  omega

/-- The greedy encoding of `input` after the pending literal bytes `pending`. -/
def rleEncodeFrom (pending : List Int) (input : List Int) : List Int :=
  match input with
  | [] => literalChunks pending
  | b :: rest =>
      let r := min (leadingRun (b :: rest)) 127
      if 3 ≤ r then
        literalChunks pending ++ [256 - (r : Int), b] ++ rleEncodeFrom [] ((b :: rest).drop r)
      else rleEncodeFrom (pending ++ (b :: rest).take r) ((b :: rest).drop r)
termination_by input.length
decreasing_by
  all_goals
    have : 1 ≤ leadingRun (b :: rest) := by
      simp [leadingRun]
    simp only [List.length_drop, List.length_cons]
    omega

/-- `rleCompress`'s output for the bytes `input`. -/
def rleEncode (input : List Int) : List Int := rleEncodeFrom [] input

end LHL.Bench.Clib.Kent.IntermediateSpecs
