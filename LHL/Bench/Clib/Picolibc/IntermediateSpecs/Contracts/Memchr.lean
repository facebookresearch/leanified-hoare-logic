-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Picolibc.IntermediateSpecs.Models.Memchr

/-!
# Contract of `memchr`
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Memchr

/-- memchr.c:54-111. `memchr(src, c, length)` on the `length` bytes at
`src`: the address of the first one equal to `(unsigned char)c` (`c % 256`),
or 0. Nothing is written. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [src, c, length] =>
        FitsS 32 c ∧ FitsU 64 length ∧ RegionValid state src length ∧
          ByteString (region state src length)
    | _ => False
  post := fun args state result final =>
    match args with
    | [src, c, length] =>
        result = (match firstIndexOf (region state src length) (c % 256) with
          | some k => src + k
          | none => 0) ∧
        final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Memchr

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
