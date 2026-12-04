-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LengthBase

/-!
# `length_base`: contract

The contract of `LengthBase`, with the few definitions that mention it: what the
function computes, against RFC 1951's tables in `ZlibFormat`, on the inputs
the C code is called with. The contract does not mention them.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthBase
open LHL LHL.Bench.Clib
/-- zlib's `base_length` table: RFC 1951's base length of each length code,
less 3 (zlib stores a length as `length - 3`), except code 28, length 258,
which zlib stores as 0 (it has no extra bits). -/
def baseLength (code : Nat) : Nat :=
  if code = 28 then 0 else ZlibFormat.lengthBase.getD code 0 - 3

/-- `length_base(code)` is `baseLength code`, for the 29 length codes. The
caller state is unchanged. -/
def spec : ReturnSpec where
  pre := fun args _ => match args with | [code] => 0 ≤ code ∧ code < 29 | _ => False
  post := fun args state result final =>
    match args with
    | [code] => result = Int.ofNat (baseLength code.toNat) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LengthBase
end
