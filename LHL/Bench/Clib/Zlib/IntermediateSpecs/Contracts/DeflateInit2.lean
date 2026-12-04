-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.DeflateInit2
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Stream

/-!
# `deflateInit2`: contract

The contract of `DeflateInit2`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit2
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit2
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `deflateInit2(strm, level, method, windowBits, memLevel, strategy, version,
stream_size)`: see `Functional.Stream.DeflateInitOutcome`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [strm, _, _, _, _, _, version, _] => Functional.Stream.InitReady state strm version
    | _ => False
  post := fun args state result final =>
    match args with
    | [strm, level, method, windowBits, memLevel, strategy, version, streamSize] =>
        Functional.Stream.DeflateInitOutcome state final strm level method windowBits memLevel
          strategy version streamSize result
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.DeflateInit2
end
