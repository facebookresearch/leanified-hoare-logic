-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Udivsi3

/-!
# Contracts of `__clzsi2` and `__udivsi3`
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace Clzsi2

/-- clzsi2.c:18-48. `__clzsi2(a)`, `a` read as its 32-bit pattern: its
number of leading zero bits, 32 for 0. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [_] => True
    | _ => False
  post := fun args state result final =>
    match args with
    | [a] => result = clz32 (BV.norm 32 a).toNat ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Clzsi2

namespace Udivsi3

/-- udivsi3.c:21-23 (int_div_impl.inc:15-42). `__udivsi3(n, d)` on `su_int`s
with `d ≠ 0`: `n / d`. Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [n, d] => FitsU 32 n ∧ FitsU 32 d ∧ d ≠ 0
    | _ => False
  post := fun args state result final =>
    match args with
    | [n, d] => result = n / d ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Udivsi3

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
