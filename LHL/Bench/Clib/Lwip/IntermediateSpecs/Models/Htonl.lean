-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Lwip.Code
import LHL.Bench.Clib.Lwip.IntermediateSpecs.Models.Common

/-!
# `lwip_htonl` as arithmetic

What def.c:89-93 computes, stated on the integer: the four bytes of the
`u32_t` value reversed. The value is read modulo 2^32, as the code's
`BitVec 32` operations read it, so `htonl` is the code's function on every
integer.
-/

namespace LHL.Bench.Clib.Lwip.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Lwip.TCB
/-- The bytes of `n`, least significant first (`TCB.wordBytes`), reversed. -/
def htonl (n : Int) : Int :=
  n / 16777216 % 256 + n / 65536 % 256 * 256 + n / 256 % 256 * 65536 + n % 256 * 16777216

end LHL.Bench.Clib.Lwip.IntermediateSpecs
