-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Picolibc.IntermediateSpecs.Models.Memcmp

/-!
# Contract of `memcmp`
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Memcmp

/-- memcmp.c:51-103. `memcmp(m1, m2, n)` on the `n` bytes at `m1` and at
`m2`: the difference of their first differing bytes, or 0. Nothing is
written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [m1, m2, n] =>
        FitsU 64 n ∧ RegionValid state m1 n ∧ RegionValid state m2 n ∧
          ByteString (region state m1 n) ∧ ByteString (region state m2 n)
    | _ => False
  post := fun args state result final =>
    match args with
    | [m1, m2, n] => result = byteCompare (region state m1 n) (region state m2 n) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Memcmp

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
