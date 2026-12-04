-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Skeetoscratch.Code

/-
skeeto's in-place URL decoder.

Source: Unlicense, the
file's header and `UNLICENSE`). One `Func`, the same branches and constants:
a pointer is a cell offset into `mem`, one cell per `char`; `int` values are
32-bit (`BV _ 32`, `BV.slt 32`), kept as their bit patterns.

Deviations:

  * The function-local `static const char values[256]` is an array of its
    own, `values`, whose contents (`values` below, the designated
    initializers of urldecode.c:7-12, every other entry 0) the contract's
    precondition states.
  * `char c` (signed on the usual targets) is held as its byte, 0 to 255:
    `c & 255`, the comparison with `'%'` and the store back are the same on
    either reading, and `(char)(accum | v)` is `BV.cast 8`.
  * The two `switch`es are `IF` chains on the same cases, in order; the
    `switch (state)` has no default and `state` is always 0, 1 or 2.
  * `state = c == '%'` is an `IF` assigning 1 or 0.
-/

namespace LHL.Bench.Clib.Skeetoscratch.Urldecode

open LHL LHL.Bench.Clib
/-- The initializer of `values[256]` (urldecode.c:7-12): one more than the
digit's value for the hexadecimal digits of either case, 0 for every other
byte. -/
def values : List Int :=
  (List.range 256).map fun i =>
    if 48 ≤ i ∧ i ≤ 57 then ((i - 48 + 1 : Nat) : Int)
    else if 65 ≤ i ∧ i ≤ 70 then ((i - 65 + 11 : Nat) : Int)
    else if 97 ≤ i ∧ i ≤ 102 then ((i - 97 + 11 : Nat) : Int)
    else 0

end LHL.Bench.Clib.Skeetoscratch.Urldecode
