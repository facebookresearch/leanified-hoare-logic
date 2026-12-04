-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# Byte-string comparison

`memcmp` (C11 7.24.4.1) orders two byte strings of the same length by their
first differing byte, as `unsigned char`; picolibc returns the difference of
those two bytes, and 0 for equal strings.
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

/-- The difference of the first differing elements of `a` and `b` at the same
index, or 0 when the shorter is a prefix of the other. -/
def byteCompare : List Int → List Int → Int
  | x :: a, y :: b => if x = y then byteCompare a b else x - y
  | _, _ => 0

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
