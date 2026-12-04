-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.BuildTree

/-!
# `build_tree`: contract

The contract of `BuildTree`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [statePtr, tree, desc, elems, extraBase, maxLength, kind, hasStatic] =>
        Ready state statePtr tree desc elems extraBase maxLength kind hasStatic
    | _ => False
  post := fun args state final =>
    match args with
    | [statePtr, tree, desc, elems, _, maxLength, kind, hasStatic] =>
        BuiltTree state final statePtr tree desc elems maxLength kind hasStatic
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.BuildTree
end
