-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.UpdateWindow

/-!
# `updatewindow`: contract

The contract of `UpdateWindow`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.UpdateWindow
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, endPtr, copy] => Ready state strm endPtr copy
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, endPtr, copy] => Post state final strm endPtr copy result
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.UpdateWindow
end
