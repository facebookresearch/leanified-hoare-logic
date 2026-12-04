-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Pdclib.Code
import LHL.Bench.Clib.Pdclib.IntermediateSpecs.Models.Libc

/-!
# Contracts of the library functions
-/

namespace LHL.Bench.Clib.Pdclib.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Tolower

/-- tolower.c:13-16. `tolower(c)` for `c` an `unsigned char` value or `EOF`
(the table's domain): `lowerC c`. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [c] => -1 ≤ c ∧ c ≤ 255
    | _ => False
  post := fun args state result final =>
    match args with
    | [c] => result = lowerC c ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Tolower

namespace Memchr

/-- The cells `memchr(s, c, n)` reads: up to the first match, or all `n`. -/
def readLength (state : Globals) (s c n : Int) : Int :=
  match memchrIndex (region state s n) c with
  | some k => k + 1
  | none => n

/-- memchr.c:11-26. `memchr(s, c, n)`: the address of the first of the `n`
cells from `s` equal to `c` as an `unsigned char`, or 0 (NULL). It reads
the cells up to that one (all `n` when there is none), which must lie in
memory. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [s, c, n] => FitsU 64 n ∧ RegionValid state s (readLength state s c n)
    | _ => False
  post := fun args state result final =>
    match args with
    | [s, c, n] =>
        result = (match memchrIndex (region state s n) c with
          | some k => s + k
          | none => 0) ∧
        final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Memchr

end LHL.Bench.Clib.Pdclib.IntermediateSpecs
