-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Common

/-!
# The `memmem` model

`memmem(3)`: the first occurrence of the byte string `needle` in `haystack`.
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

/-- The least index at which `needle` occurs in `hay` (as a contiguous
block), or `none`. -/
def memmemIndex (hay needle : List Int) : Option Nat :=
  if needle.isPrefixOf hay then some 0
  else
    match hay with
    | [] => none
    | _ :: rest => (memmemIndex rest needle).map (· + 1)

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
