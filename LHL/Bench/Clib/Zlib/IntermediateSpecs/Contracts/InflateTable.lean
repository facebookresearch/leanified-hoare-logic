-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateTable

/-!
# `inflate_table`: contract

The contract of `InflateTable`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateTable
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB LHL.Bench.Clib.Zlib.StaticMemory
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [kind, lens, codes, tablePtr, bitsPtr, work] =>
        Pre state kind lens codes tablePtr bitsPtr work
    | _ => False
  post := fun args state result final =>
    match args with
    | [kind, lens, codes, tablePtr, bitsPtr, work] =>
        result = 0 ∧ Success state final kind lens codes tablePtr bitsPtr work
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateTable
end
