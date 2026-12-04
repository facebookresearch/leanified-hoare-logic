-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Common

/-!
# The `memcmp` sign

C11 7.24.4.1: `memcmp` compares the bytes, read as `unsigned char`; the
sign of the result is the sign of the difference of the first pair that
differs. `timingsafe_memcmp(3)` returns exactly -1, 0 or 1.
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

/-- -1, 0 or 1: the order of the first differing pair of bytes of two
sequences of the same length, 0 when there is none. -/
def memcmpSign : List Int → List Int → Int
  | x :: xs, y :: ys => if x = y then memcmpSign xs ys else if x < y then -1 else 1
  | _, _ => 0

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
