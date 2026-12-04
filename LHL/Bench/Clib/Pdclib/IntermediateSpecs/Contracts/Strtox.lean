-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Pdclib.Code
import LHL.Bench.Clib.Pdclib.IntermediateSpecs.Models.Strtox

/-!
# Contract of the digit-sequence parser
-/

namespace LHL.Bench.Clib.Pdclib.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace StrtoxMain

/-- The digits `_PDCLIB_strtox_main(p, base, …)` parses: those starting at
`*p`. -/
def parsed (state : Globals) (p base : Int) : List Int := baseDigits base (charsAt state (cell state p))

/-- _PDCLIB_strtox_main.c:14-55. `_PDCLIB_strtox_main(p, base, error, limit,
sign)`, `p` the address of the cursor `*p`, `base` from 1 to 36, `limit` a
`uintmax_t`, and the global `_PDCLIB_digits` the address of its table, away
from the cursor. With `ds` the digits at `*p` (`parsed`), which it reads
with the character after them:

  * no digit: the result is 0 and `*p` NULL (0);
  * their value at most `limit`: the result is the value, `*p` moves past
    the digits;
  * otherwise the result is `error`, `*p` moves past the digits, `*sign` is
    `'+'` and `errno` is `ERANGE`.

Nothing else changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [p, base, _error, limit, sign] =>
        1 ≤ base ∧ base ≤ 36 ∧ FitsU 64 limit ∧ RegionValid state p 1 ∧
          RegionValid state (cell state p) ((parsed state p base).length + 1) ∧
          Disjoint p 1 (cell state p) ((parsed state p base).length + 1) ∧
          0 < state.vars "_PDCLIB_digits" ∧
          region state (state.vars "_PDCLIB_digits") 36 = digitTable ∧
          RegionValid state (state.vars "_PDCLIB_digits") 36 ∧
          Disjoint p 1 (state.vars "_PDCLIB_digits") 36 ∧
          (limit < digitsValue base (parsed state p base) → RegionValid state sign 1)
    | _ => False
  post := fun args state result final =>
    match args with
    | [p, base, error, limit, sign] =>
        let ds := parsed state p base
        let moved := setCell state p (cell state p + ds.length)
        if ds = [] then result = 0 ∧ final = setCell state p 0
        else if digitsValue base ds ≤ limit then
          result = digitsValue base ds ∧ final = moved
        else result = error ∧ final = (setCell moved sign 43).setVar "errno" 34
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end StrtoxMain

end LHL.Bench.Clib.Pdclib.IntermediateSpecs
