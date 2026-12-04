-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Getopt

/-!
# Contracts of `gcd` and `permute_args`
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Gcd

/-- getopt_long.c:126-139. `gcd(a, b)` on `int`s `a ≥ 0` and `b > 0`: their
greatest common divisor. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [a, b] => 0 ≤ a ∧ 0 < b ∧ FitsS 32 a ∧ FitsS 32 b
    | _ => False
  post := fun args state result final =>
    match args with
    | [a, b] => result = (Int.gcd a b : Int) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Gcd

namespace PermuteArgs

/-- getopt_long.c:146-176. `permute_args(start, end, opt_end, nargv)` with
`0 ≤ start ≤ end < opt_end` (`int`s) on the `char *` cells `nargv[start ..
opt_end)`: the block `[end, opt_end)` comes first, then `[start, end)`, each
in its order. Nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [start, end_, optEnd, nargv] =>
        0 ≤ start ∧ start ≤ end_ ∧ end_ < optEnd ∧ FitsS 32 optEnd ∧
          RegionValid state (nargv + start) (optEnd - start)
    | _ => False
  post := fun args state final =>
    match args with
    | [start, end_, optEnd, nargv] =>
        final = withMemory state
          (writeBlock (memory state) (nargv + start)
            (exchangeBlocks (region state (nargv + start) (optEnd - start))
              (end_ - start).toNat))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end PermuteArgs

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
