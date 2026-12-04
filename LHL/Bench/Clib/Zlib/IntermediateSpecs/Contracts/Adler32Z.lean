-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Adler32Z

/-!
# `adler32_z`: contract

The contract of `Adler32Z`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Adler32Z
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [initial, buf, length] => Ready state initial buf length
    | _ => False
  post := fun args state result final =>
    match args with
    | [initial, buf, length] =>
        result = value state initial buf length ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.Adler32Z
end
