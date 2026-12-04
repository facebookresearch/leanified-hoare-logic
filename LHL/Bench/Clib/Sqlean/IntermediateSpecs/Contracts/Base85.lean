-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Sqlean.Code
import LHL.Bench.Clib.Sqlean.IntermediateSpecs.Models.Base85

/-!
# Contract of the Ascii85 decoder
-/

namespace LHL.Bench.Clib.Sqlean.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Base85Decode

/-- base85.c:89-150. `base85_decode(src, len, dst, out_len)` on the text
`[src, src + len)`: `dst` has room for exactly those bytes and does not overlap
the text. `len < 2 ^ 62` keeps `i + 5` and `pos + 4` below `2 ^ 64`, so the
`size_t` counters never wrap. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [src, len, dst, outLen] =>
        FitsU 64 len ∧ len < 2 ^ 62 ∧ RegionValid state src len ∧ ByteString (region state src len) ∧
          RegionValid state dst (ascii85Decode (region state src len)).1.length ∧
          Disjoint src len dst (ascii85Decode (region state src len)).1.length ∧
          RegionValid state outLen 1
    | _ => False
  post := fun args state result final =>
    match args with
    | [src, len, dst, outLen] =>
        let decoded := ascii85Decode (region state src len)
        let written := withMemory state (writeBlock (memory state) dst decoded.1)
        if decoded.2 then result = 1 ∧ final = setCell written outLen decoded.1.length
        else result = 0 ∧ final = written
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Base85Decode

end LHL.Bench.Clib.Sqlean.IntermediateSpecs
