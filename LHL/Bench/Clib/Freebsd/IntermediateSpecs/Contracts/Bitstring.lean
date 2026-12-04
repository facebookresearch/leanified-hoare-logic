-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Bitstring

/-!
# Contracts of `ffsl`, `bit_ntest` and `bit_ff_area_at_`
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Ffsl

/-- ffs.c:37-47 at the width of `long`. `ffsl(mask)`, `mask` read as its
64-bit pattern: `ffs` of it. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [_] => True
    | _ => False
  post := fun args state result final =>
    match args with
    | [mask] => result = ffs (BV.norm 64 mask).toNat ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Ffsl

namespace BitNtest

/-- bitstring.h:155-180. `bit_ntest(bitstr, start, stop, match)` with
`start ≤ stop` (`size_t`s) on a bit string whose words `start / 64` to
`stop / 64` are valid: 1 when the bits `start` to `stop` are all set
(`match ≠ 0`) or all clear (`match = 0`), 0 otherwise. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [bitstr, start, stop, match_] =>
        0 ≤ bitstr ∧ FitsU 64 start ∧ FitsU 64 stop ∧ start ≤ stop ∧ FitsS 32 match_ ∧
          RegionValid state (bitstr + start / 64) (stop / 64 - start / 64 + 1)
    | _ => False
  post := fun args state result final =>
    match args with
    | [bitstr, start, stop, match_] =>
        result = truth (allBits (bitWords state bitstr) start.toNat stop.toNat (match_ ≠ 0)) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end BitNtest

namespace BitFfAreaAt

/-- bitstring.h:277-318. `bit_ff_area_at_(bitstr, start, nbits, size, match)`
with `size ≥ 1` on a bit string of `nbits` bits (`(nbits + 63) / 64` words):
the first position at or after `start` where `size` bits, all set
(`match ≠ 0`) or all clear (`match = 0`), begin and end within `nbits`; -1
when there is none. `start + size` does not wrap and `nbits + 64 ≤ 2^63`
(`ssize_t` positions). Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [bitstr, start, nbits, size, match_] =>
        FitsU 64 start ∧ FitsU 64 nbits ∧ FitsU 64 size ∧ 1 ≤ size ∧
          start + size < 2 ^ 64 ∧ nbits + 64 ≤ 2 ^ 63 ∧ FitsS 32 match_ ∧
          RegionValid state bitstr ((nbits + 63) / 64)
    | _ => False
  post := fun args state result final =>
    match args with
    | [bitstr, start, nbits, size, match_] =>
        result = firstRun (bitWords state bitstr) start.toNat nbits.toNat size.toNat (match_ ≠ 0) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end BitFfAreaAt

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
