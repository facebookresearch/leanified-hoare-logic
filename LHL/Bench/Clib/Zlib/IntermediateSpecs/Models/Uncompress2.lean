-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Inflate
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `uncompress2`: definitions

The definitions filed under `Uncompress2` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/Uncompress2.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Uncompress2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.Constants
def decompressionPost (decodes : Inflate.DecodeRelation) (state : Globals)
    (dest destLen source sourceLen result : Int) (final : Globals) : Prop :=
  let capacity := PutByte.cell state destLen
  let available := PutByte.cell state sourceLen
  let produced := PutByte.cell final destLen
  let consumed := PutByte.cell final sourceLen
  region final source available = region state source available ∧
    (result = Z_OK →
      0 ≤ produced ∧ produced ≤ capacity ∧
        0 ≤ consumed ∧ consumed ≤ available ∧
        RegionValid final dest produced ∧ ByteString (region final dest produced) ∧
        decodes (region state source consumed) (region final dest produced))
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Uncompress2
end
