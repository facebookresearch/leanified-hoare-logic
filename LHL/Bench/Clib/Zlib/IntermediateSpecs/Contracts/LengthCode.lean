-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthCode

/-!
# `length_code`: contract

The contract of `LengthCode`, with the few definitions that mention it: what the
function computes, against RFC 1951's tables in `ZlibFormat`, on the inputs
the C code is called with. The contract does not mention them.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthCode
open LHL LHL.Bench.Clib
/-- `length_code(lc)` is the length code of the length `lc + 3`, for the
lengths 3 to 258 (`0 ≤ lc < 256`). The caller state is unchanged. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [lengthMinusThree] => 0 ≤ lengthMinusThree ∧ lengthMinusThree < 256
    | _ => False
  post := fun args state result final =>
    match args with
    | [lengthMinusThree] =>
        result = Int.ofNat (codeOfLength (lengthMinusThree.toNat + 3)) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthCode
end
