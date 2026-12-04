-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Pdclib.Code
import LHL.Bench.Clib.Pdclib.IntermediateSpecs.Models.Bigint

/-!
# Contracts of the big-integer functions

A `_PDCLIB_bigint_t` at `p` is `size` (`cell state p`) and the digits
`bigintDigits state p`; its digits are 32-bit (`Unsigned 32`) and its size
at most 35, the length of `data`. The stack object of `bigint_mul` lies
from the global `stack` (`Code/Layout.lean`): its contract names it and
states what is left there.
-/

namespace LHL.Bench.Clib.Pdclib.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace BigintFromDigit

/-- _PDCLIB_bigint_from_digit.c:11-15. `_PDCLIB_bigint_from_digit(bigint,
digit)` on a 32-bit `digit`: `size` 1 (0 when `digit` is 0) and `data[0]`
`digit`. Nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [bigint, digit] => RegionValid state bigint 2 ∧ FitsU 32 digit
    | _ => False
  post := fun args state final =>
    match args with
    | [bigint, digit] =>
        final = withMemory state
          (writeBlock (memory state) bigint [if digit = 0 then 0 else 1, digit])
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end BigintFromDigit

namespace BigintFromBigint

/-- _PDCLIB_bigint_from_bigint.c:11-21. `_PDCLIB_bigint_from_bigint(bigint,
other)`: Nothing else
changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [bigint, other] =>
        0 ≤ cell state other ∧ cell state other ≤ 35 ∧
          RegionValid state other (1 + cell state other) ∧
          RegionValid state bigint (1 + cell state other) ∧
          (bigint = other ∨ Disjoint bigint (1 + cell state other) other (1 + cell state other))
    | _ => False
  post := fun args state final =>
    match args with
    | [bigint, other] =>
        final = withMemory state
          (writeBlock (memory state) bigint (cell state other :: bigintDigits state other))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end BigintFromBigint

namespace BigintMul

/-- _PDCLIB_bigint_mul.c:11-61. `_PDCLIB_bigint_mul(bigint, other)`: with no
digit in either, `*bigint` is set to zero by `_PDCLIB_bigint_from_digit`
(`size` 0, `data[0]` 0). Otherwise the product of the two numbers, which
must be non-zero and have room for `size + size` digits, is computed in `m + n`
digits in the stack object `result` and normalized; The two operands may be the same struct: everything
is read before `*bigint` is written. Nothing else changes. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [bigint, other] =>
        RegionValid state bigint 36 ∧
          0 ≤ cell state bigint ∧ cell state bigint ≤ 35 ∧
          0 ≤ cell state other ∧ cell state other ≤ 35 ∧
          RegionValid state other (1 + cell state other) ∧
          Unsigned 32 (bigintDigits state bigint) ∧ Unsigned 32 (bigintDigits state other) ∧
          (cell state other ≠ 0 → cell state bigint ≠ 0 →
            cell state other + cell state bigint ≤ 35 ∧
            bigValue (bigintDigits state other) ≠ 0 ∧ bigValue (bigintDigits state bigint) ≠ 0 ∧
            RegionValid state (state.vars "stack") 36 ∧
            Disjoint (state.vars "stack") 36 bigint 36 ∧
            Disjoint (state.vars "stack") 36 other (1 + cell state other))
    | _ => False
  post := fun args state final =>
    match args with
    | [bigint, other] =>
        if cell state other = 0 ∨ cell state bigint = 0 then
          final = withMemory state (writeBlock (memory state) bigint [0, 0])
        else
          let product := mulDigits (bigintDigits state bigint) (bigintDigits state other)
          let digits := normalize product
          final = withMemory state
            (writeBlock
              (writeBlock (memory state) (state.vars "stack")
                ((digits.length : Int) :: product ++ List.replicate (35 - product.length) 0))
              bigint ((digits.length : Int) :: digits))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end BigintMul

end LHL.Bench.Clib.Pdclib.IntermediateSpecs
