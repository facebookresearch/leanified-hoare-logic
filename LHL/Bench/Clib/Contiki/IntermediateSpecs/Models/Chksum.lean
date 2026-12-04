-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Contiki.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The Internet checksum model

RFC 1071: the checksum of a byte string is the 16-bit ones'-complement sum
of its big-endian 16-bit words, an odd last byte padded on the right with a
zero byte (section 4.1). Ones'-complement addition is addition modulo
`2^16 - 1 = 65535` (section 2, "end around carry"), whose result is kept in
`[0, 65535]`: the sum is 0 only when every summand is 0, and otherwise the
representative of the total modulo 65535 in `[1, 65535]` (so that a nonzero
multiple of 65535 sums to `0xFFFF`, ones'-complement "negative zero").
-/

namespace LHL.Bench.Clib.Contiki.IntermediateSpecs

/-- The big-endian 16-bit words of a byte string, an odd last byte padded
on the right with a zero byte. -/
def be16Words : List Int → List Int
  | [] => []
  | [b] => [b * 256]
  | b0 :: b1 :: rest => (b0 * 256 + b1) :: be16Words rest

/-- The ones'-complement sum of the 16-bit value `sum0` and the words of
`bytes`: 0 when the total is 0, else the total's residue modulo 65535 taken
in `[1, 65535]`. -/
def onesComplementSum (sum0 : Int) (bytes : List Int) : Int :=
  let total := sum0 + (be16Words bytes).sum
  if total = 0 then 0 else (total - 1) % 65535 + 1

end LHL.Bench.Clib.Contiki.IntermediateSpecs
