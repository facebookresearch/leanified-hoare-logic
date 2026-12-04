-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Common

/-!
# The `strcspn` model

C11 7.24.5.3: `strcspn(s1, s2)` is the length of the maximum initial segment
of the string `s1` that consists entirely of characters not from the string
`s2`.
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

/-- The length of the longest prefix of `s` none of whose bytes is in
`reject`. -/
def cspan (s reject : List Int) : Nat :=
  (s.takeWhile (fun c => decide (c ∉ reject))).length

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
