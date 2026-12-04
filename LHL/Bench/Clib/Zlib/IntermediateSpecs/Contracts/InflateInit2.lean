-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.InflateInit2
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream

/-!
# `inflateInit2`: contract

The contract of `InflateInit2`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit2
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `inflateInit2(strm, windowBits, version, stream_size)`: see
`Functional.Stream.InflateInitOutcome`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, _, version, _] => Functional.Stream.InitReady state strm version
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, windowBits, version, streamSize] =>
        Functional.Stream.InflateInitOutcome state final strm windowBits version streamSize result
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.InflateInit2
end
