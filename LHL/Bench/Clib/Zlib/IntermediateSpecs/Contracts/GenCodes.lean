-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.GenCodes

/-!
# `gen_codes`: contract

The contract of `GenCodes`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.GenCodes
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [tree, maxCode, blCount] => Ready state tree maxCode blCount
    | _ => False
  post := fun args state final =>
    match args with
    | [tree, maxCode, blCount] => Post state final tree maxCode blCount
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.GenCodes
end
