-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Natsort.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The natural-order model

Strings are lists of bytes (0-255). The C locale's classes: digits `'0'` to
`'9'`, white space (space, `\t`, `\n`, `\v`, `\f`, `\r`), and the upper-case
map of `'a'` to `'z'`. Characters compare as C's `char`, signed on x86-64
(`signedChar`: a byte from 128 up is negative). Comparisons return -1, 0 or
1.

Natural order (Martin Pool's `strnatcmp`) compares two strings so that
numbers embedded in them compare by value: "rfc822" < "rfc1822". As the code
computes it (`natCmp`):

  * white space is skipped in both strings before each comparison step;
  * where both strings continue with digits, the two digit runs compare as
    numbers: right-aligned (`compareRight`: the longer run is the larger
    number, equal lengths compare digit by digit, which for runs without
    leading zeros is the comparison of their values), or left-aligned as
    the digits of a fraction (`lexOrder`: digit by digit, a run that ends
    first is smaller) when either run starts with `'0'`; runs that differ
    decide;
  * otherwise, or when the runs are equal, the two current characters
    compare (upper-cased when folding case), the end of a string reading as
    NUL; equal characters move both strings on by one character. Equal runs
    are thereby walked one digit at a time, each digit starting a (shorter,
    still equal) run again.
-/

namespace LHL.Bench.Clib.Natsort.IntermediateSpecs

open LHL LHL.Bench.Clib LHL.Bench.Clib.Hard
/-- The bytes from `p` to the end of memory, as `unsigned char` values. -/
def charsAt (state : Globals) (p : Int) : List Int :=
  ((memory state).drop p.toNat).map (BV.norm 8)

/-- The bytes of the NUL-terminated string at `s`, up to and without the NUL.
A string meeting `CString state s n` has `n` of them. -/
def cstringAt (state : Globals) (s : Int) : List Int :=
  (charsAt state s).takeWhile (· ≠ 0)

/-- `isdigit` of the C locale. -/
def isDigit (c : Int) : Bool := 48 ≤ c ∧ c ≤ 57

/-- `isspace` of the C locale. -/
def isSpace (c : Int) : Bool := c = 32 ∨ (9 ≤ c ∧ c ≤ 13)

/-- `toupper` of the C locale. -/
def toUpper (c : Int) : Int := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

/-- The byte as a (signed) `char`. -/
def signedChar (c : Int) : Int := if c < 128 then c else c - 256

/-- The digit run a string starts with. -/
def digitRun (s : List Int) : List Int := s.takeWhile isDigit

/-- The digit run starting at `p` in memory. -/
def digitRunAt (state : Globals) (p : Int) : List Int := digitRun (charsAt state p)

/-- -1, 0 or 1 as `x` is below, equal to or above `y`. -/
def compareInt (x y : Int) : Int := if x < y then -1 else if y < x then 1 else 0

/-- Lexicographic order of two strings of `char`s, a proper prefix being
smaller. -/
def lexOrder : List Int → List Int → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | x :: xs, y :: ys =>
      if compareInt (signedChar x) (signedChar y) ≠ 0 then compareInt (signedChar x) (signedChar y)
      else lexOrder xs ys

/-- Two digit runs as right-aligned numbers: the longer is larger, runs of
the same length compare digit by digit. -/
def compareRight (runA runB : List Int) : Int :=
  if runA.length ≠ runB.length then compareInt runA.length runB.length else lexOrder runA runB

/-- Two digit runs as left-aligned digit strings (fractions). -/
def compareLeft (runA runB : List Int) : Int := lexOrder runA runB

/-- The first character of a string, NUL at its end. -/
def current (s : List Int) : Int := s.headD 0

/-- The natural-order comparison of two strings, upper-casing letters when
`fold` is set. -/
def natCmp (fold : Bool) (xs ys : List Int) : Int :=
  let xs' := xs.dropWhile isSpace
  let ys' := ys.dropWhile isSpace
  let ca := current xs'
  let cb := current ys'
  let runs :=
    if isDigit ca ∧ isDigit cb then
      if ca = 48 ∨ cb = 48 then compareLeft (digitRun xs') (digitRun ys')
      else compareRight (digitRun xs') (digitRun ys')
    else 0
  if runs ≠ 0 then runs
  else if xs' = [] ∧ ys' = [] then 0
  else
    let ua := if fold then toUpper ca else ca
    let ub := if fold then toUpper cb else cb
    if compareInt (signedChar ua) (signedChar ub) ≠ 0 then compareInt (signedChar ua) (signedChar ub)
    else natCmp fold xs'.tail ys'.tail
termination_by xs.length + ys.length
decreasing_by
  have hx : (xs.dropWhile isSpace).length ≤ xs.length := (List.dropWhile_sublist _).length_le
  have hy : (ys.dropWhile isSpace).length ≤ ys.length := (List.dropWhile_sublist _).length_le
  rename_i h _
  have h' : ¬(xs.dropWhile isSpace = [] ∧ ys.dropWhile isSpace = []) := h
  simp only [List.length_tail]
  rcases hxs : xs.dropWhile isSpace with _ | ⟨x, rest⟩ <;>
    rcases hys : ys.dropWhile isSpace with _ | ⟨y, rest'⟩ <;>
    simp only [hxs, hys, List.length_nil, List.length_cons, not_true, and_self,
      reduceCtorEq, and_false, false_and] at h' hx hy ⊢ <;> omega

end LHL.Bench.Clib.Natsort.IntermediateSpecs
