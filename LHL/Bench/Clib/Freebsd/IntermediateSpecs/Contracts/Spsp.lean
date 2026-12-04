-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Common

/-!
# Contracts of `mulmod` and `powmod`
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Mulmod

/-- spsp.c:33-55. `mulmod(a, b, n)` on `uint64_t`s with `n > 0`:
`a * b mod n`. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [a, b, n] => FitsU 64 a ∧ FitsU 64 b ∧ FitsU 64 n ∧ 0 < n
    | _ => False
  post := fun args state result final =>
    match args with
    | [a, b, n] => result = a * b % n ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Mulmod

namespace Powmod

/-- spsp.c:58-71. `powmod(a, r, n)` on `uint64_t`s with `n > 0`:
`a^r mod n`, and 1 when `r = 0` (even for `n = 1`). Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [a, r, n] => FitsU 64 a ∧ FitsU 64 r ∧ FitsU 64 n ∧ 0 < n
    | _ => False
  post := fun args state result final =>
    match args with
    | [a, r, n] => result = (if r = 0 then 1 else a ^ r.toNat % n) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Powmod

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
