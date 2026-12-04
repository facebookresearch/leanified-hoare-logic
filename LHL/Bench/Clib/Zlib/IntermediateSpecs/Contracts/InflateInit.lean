-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateInit
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateInit2
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Contracts.InflateInit2

/-!
# `inflateInit`: contract

The contract of `InflateInit`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, version, streamSize] =>
        InflateInit2.Ready state strm
          LHL.Bench.Clib.Zlib.InflateInit.defaultWindowBits version streamSize
    | _ => False
  post := fun args state returned final =>
    match args with
    | [strm, version, streamSize] =>
        let expected := outcome state strm version streamSize
        returned = expected.1 ∧ final = expected.2
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := ReturnSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `inflateInit(strm, version, stream_size)` is `inflateInit2` with a 32 KiB
window and the zlib wrapper (15) (`Functional.Stream.InflateInitOutcome`). -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, version, _] => Functional.Stream.InitReady state strm version
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, version, streamSize] =>
        Functional.Stream.InflateInitOutcome state final strm 15 version streamSize result
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit
end
