-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Common

/-!
# The block exchange of `getopt_long`

`permute_args(panonopt_start, panonopt_end, opt_end, nargv)` exchanges the
block of non-options `[panonopt_start, panonopt_end)` with the block of
options `[panonopt_end, opt_end)` that follows it, each keeping its order.
`gcd`'s model is `Int.gcd`.
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

/-- `seg` with its first `k` elements moved after the others, both blocks in
their order. -/
def exchangeBlocks (seg : List Int) (k : Nat) : List Int := seg.drop k ++ seg.take k

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
