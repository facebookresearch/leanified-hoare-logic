-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The first occurrence of a byte string

`memmem(h, hl, n, nl)` finds the first position at which the `nl` bytes of
`n` occur in the `hl` bytes of `h`; the empty needle occurs at 0.
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

/-- The first index at which `n` occurs in `h`, if any. -/
def firstOccurrence (h n : List Int) : Option Nat :=
  (List.range (h.length + 1 - n.length)).find? (fun p => decide ((h.drop p).take n.length = n))

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
