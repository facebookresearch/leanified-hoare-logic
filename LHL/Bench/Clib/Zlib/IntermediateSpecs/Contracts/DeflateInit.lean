-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateInit
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateInit2
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.DeflateInit2

/-!
# `deflateInit`: contract

The contract of `DeflateInit`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, level, version, streamSize] =>
        DeflateInit2.Ready state strm level Constants.Z_DEFLATED 15 8
          Constants.Z_DEFAULT_STRATEGY version streamSize
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, level, version, streamSize] =>
        let expected := outcome state strm level version streamSize
        result = expected.1 ∧ final = expected.2
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := ReturnSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `deflateInit(strm, level, version, stream_size)` is `deflateInit2` with
zlib's defaults: method `Z_DEFLATED`, a 32 KiB window with the zlib wrapper
(15), memory level 8, the default strategy. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, _, version, _] => Functional.Stream.InitReady state strm version
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, level, version, streamSize] =>
        Functional.Stream.DeflateInitOutcome state final strm level Constants.Z_DEFLATED 15 8
          Constants.Z_DEFAULT_STRATEGY version streamSize result
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit
end
