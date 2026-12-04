-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Picolibc.Code
import LHL.Bench.Clib.Picolibc.IntermediateSpecs.Models.Isdigit

/-!
# Version-order comparison, as musl and picolibc compute it

`strverscmp(l, r)` compares two strings in "version order" (GNU): equal
strings give 0; otherwise everything is decided at the first differing byte
`i`, by looking at the run of digits that the common prefix ends with (from
`dp`, after its last non-digit; possibly empty) continued past `i`:

* when the bytes at `dp` of both strings are at most `'9'` (code 57): a
  longer run of digits from `i` on is greater, whatever the digits (musl
  tests `l[dp] - '1' < 9U`, "a nonzero digit"; picolibc's `l[dp] < '1' + 9U`
  holds for every byte up to `'9'`, `'0'` and the non-digits below it
  included, and the model follows picolibc); with runs of equal length, the
  first differing bytes are compared;
* otherwise, when that run of the common prefix is not empty and all `'0'`,
  and a digit follows in one of the strings: the bytes at `i` are compared
  after subtracting `'0'` modulo 256, so that a digit sorts below every
  non-digit (a run of leading zeros reads as a fraction);
* otherwise the bytes at `i` are compared.

Strings are lists of their bytes without the terminating NUL, which the
comparison sees after the last byte.
-/

namespace LHL.Bench.Clib.Picolibc.IntermediateSpecs

/-- The length of the longest common prefix. -/
def commonPrefix : List Int → List Int → Nat
  | x :: a, y :: b => if x = y then commonPrefix a b + 1 else 0
  | _, _ => 0

/-- Where the run of digits ending the first `i` bytes of `s` starts: `i`
less that run's length. -/
def digitRunStart (s : List Int) (i : Nat) : Nat :=
  i - ((s.take i).reverse.takeWhile isDigit).length

/-- The length of the run of digits starting at index `j` of `s`. -/
def digitRun (s : List Int) (j : Nat) : Nat := ((s.drop j).takeWhile isDigit).length

/-- `strverscmp` of the strings `l` and `r` (bytes, no NUL). -/
def strverscmpModel (l r : List Int) : Int :=
  if l = r then 0 else
    let ls := l ++ [0]
    let rs := r ++ [0]
    let i := commonPrefix ls rs
    let dp := digitRunStart ls i
    let li := ls.getD i 0
    let ri := rs.getD i 0
    if ls.getD dp 0 < 58 ∧ rs.getD dp 0 < 58 then
      if digitRun rs i < digitRun ls i then 1
      else if digitRun ls i < digitRun rs i then -1
      else li - ri
    else if ((ls.take i).drop dp).all (· = 48) ∧ dp < i ∧ (isDigit li ∨ isDigit ri) then
      (li - 48) % 256 - (ri - 48) % 256
    else li - ri

/-- The bytes of the NUL-terminated string at `s`, without the NUL: the
cells from `s` up to the first zero. Meant for a string in memory
(`CString`). -/
def cstringAt (state : Globals) (s : Int) : List Int :=
  ((Hard.memory state).drop s.toNat).takeWhile (fun c => c ≠ 0)

end LHL.Bench.Clib.Picolibc.IntermediateSpecs
