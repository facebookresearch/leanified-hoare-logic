-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Pdclib.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The big-integer model

A `_PDCLIB_bigint_t` holds a natural number in base 2^32, least significant
digit first: `size` digits in `data` (`bigValue`). `toDigits n v` is the `n`
least significant digits of `v`; `normalize` drops the most significant
zero digits.

  * Multiplication (`mulDigits`): the product of two numbers of `m` and `n`
    digits has at most `m + n` digits; the code computes all `m + n`, then
    normalizes.
-/

namespace LHL.Bench.Clib.Pdclib.IntermediateSpecs

open LHL LHL.Bench.Clib LHL.Bench.Clib.Hard
/-- The number the base-2^32 digits write, least significant first. -/
def bigValue (digits : List Int) : Int := digits.foldr (fun d acc => d + 2 ^ 32 * acc) 0

/-- The `n` least significant base-2^32 digits of `v`. -/
def toDigits (n : Nat) (v : Int) : List Int :=
  (List.range n).map fun i => v / 2 ^ (32 * i) % 2 ^ 32

/-- The digits without the most significant zero digits. -/
def normalize (digits : List Int) : List Int := (digits.reverse.dropWhile (· = 0)).reverse

/-- The `m + n` digits of the product of numbers of `m` and `n` digits. -/
def mulDigits (xs ys : List Int) : List Int :=
  toDigits (xs.length + ys.length) (bigValue xs * bigValue ys)

/-- The digits of the `_PDCLIB_bigint_t` at `p`: `size` cells from `data`. -/
def bigintDigits (state : Globals) (p : Int) : List Int := region state (p + 1) (cell state p)

end LHL.Bench.Clib.Pdclib.IntermediateSpecs
