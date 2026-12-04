-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.IntermediateSpecs.Contracts.Inflate

/-!
# Contracts of `adler32.c` and `tinfzlib.c`

Exact, as in `Inflate.lean`: `tinf_adler32` computes `adlerM`, `read_be32`
`readBe32M`, and `tinf_zlib_uncompress` ends as `ZlibRun` says. -/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
namespace ReadBe32

/-- tinfzlib.c:28-34. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [p] => Valid (memory state) p 4
    | _ => False
  post := fun args state result final =>
    match args with
    | [p] => result = readBe32M (memory state) p ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ReadBe32

namespace TinfAdler32

/-- adler32.c:36-95, on `length` cells, `length` an `unsigned int`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [data, length] => FitsUInt length ∧ Valid (memory state) data length
    | _ => False
  post := fun args state result final =>
    match args with
    | [data, length] => result = adlerM (slice (memory state) data length) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end TinfAdler32

namespace ZlibUncompress

/-- tinfzlib.c:36-95. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [dest, destLen, source, sourceLen] =>
        state.vars "mem_cap" = ((memory state).length : Int) ∧ FitsUInt sourceLen ∧
          CallRegions (memory state) (state.vars "heap_top") dest destLen source sourceLen
    | _ => False
  post := fun args state result final =>
    ∃ contents : List Int,
      ZlibRun (state.vars "heap_top") args (memory state) result contents ∧
        final = withMemory state contents

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ZlibUncompress

end LHL.Bench.Clib.Tinf.IntermediateSpecs
