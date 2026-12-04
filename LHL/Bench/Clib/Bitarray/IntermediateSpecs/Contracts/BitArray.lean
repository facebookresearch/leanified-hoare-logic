-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Bitarray.Code
import LHL.Bench.Clib.Bitarray.IntermediateSpecs.Models.BitArray

/-!
# Contracts of the next-set-bit search
-/

namespace LHL.Bench.Clib.Bitarray.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace TrailingZeros

/-- bit_macros.h:22. `trailing_zeros(x)` on a `uint64_t`: the index of its
least significant set bit, 64 for 0. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [x] => FitsU 64 x
    | _ => False
  post := fun args state result final =>
    match args with
    | [x] => result = ctz64 x ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end TrailingZeros

namespace FindNextSetBit

/-- bit_array.c:1022-1044. Otherwise the
result is 0 and nothing changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [ba, offset, res] =>
        let words := cell state ba
        let nbits := cell state (ba + 1)
        let nwords := cell state (ba + 2)
        RegionValid state ba 3 ∧ FitsU 64 offset ∧ FitsU 64 nbits ∧ FitsU 64 nwords ∧
          offset < nbits ∧ nbits ≤ 64 * nwords ∧ 64 * nwords ≤ 2 ^ 64 ∧
          RegionValid state words nwords ∧ Unsigned 64 (region state words nwords) ∧
          RegionValid state res 1
    | _ => False
  post := fun args state result final =>
    match args with
    | [ba, offset, res] =>
        let words := cell state ba
        let nbits := cell state (ba + 1)
        let nwords := cell state (ba + 2)
        match nextSetBit (region state words nwords) offset.toNat nbits.toNat with
        | some k => result = 1 ∧ final = setCell state res k
        | none => result = 0 ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end FindNextSetBit

end LHL.Bench.Clib.Bitarray.IntermediateSpecs
