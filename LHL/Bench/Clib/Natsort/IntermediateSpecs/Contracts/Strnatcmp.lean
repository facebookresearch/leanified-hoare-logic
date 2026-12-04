-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Natsort.Code
import LHL.Bench.Clib.Natsort.IntermediateSpecs.Models.Strnatcmp

/-!
# Contracts of the natural-order comparison

Leaves first: the three character classes, the two digit-run comparisons,
then `strnatcmp0`. None of the functions writes memory: each leaves the
state as it found it (`final = state`).
-/

namespace LHL.Bench.Clib.Natsort.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace NatIsdigit

/-- strnatcmp.c:43-47. `nat_isdigit(a)`: 1 when the byte of `a` is a digit,
else 0. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [_a] => True
    | _ => False
  post := fun args state result final =>
    match args with
    | [a] => result = (if isDigit (BV.norm 8 a) then 1 else 0) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end NatIsdigit

namespace NatIsspace

/-- strnatcmp.c:50-54. `nat_isspace(a)`: 1 when the byte of `a` is white
space, else 0. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [_a] => True
    | _ => False
  post := fun args state result final =>
    match args with
    | [a] => result = (if isSpace (BV.norm 8 a) then 1 else 0) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end NatIsspace

namespace NatToupper

/-- strnatcmp.c:57-61. `nat_toupper(a)`: the byte of `a`, upper-cased. -/
def spec : ReturnSpec where
  pre := fun args _ =>
    match args with
    | [_a] => True
    | _ => False
  post := fun args state result final =>
    match args with
    | [a] => result = toUpper (BV.norm 8 a) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end NatToupper

/-- The cells `compare_right` and `compare_left` read: at `a` and at `b`, one
past the shorter digit run (the character that ends it). -/
def RunsReadable (state : Globals) (a b : Int) : Prop :=
  RegionValid state a (min (digitRunAt state a).length (digitRunAt state b).length + 1) ∧
    RegionValid state b (min (digitRunAt state a).length (digitRunAt state b).length + 1)

namespace CompareRight

/-- strnatcmp.c:65-92. `compare_right(a, b)` on the digit runs starting at `a`
and `b`: their comparison as right-aligned numbers. It reads up to the end of
the shorter run, which must lie in memory. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [a, b] => RunsReadable state a b
    | _ => False
  post := fun args state result final =>
    match args with
    | [a, b] =>
        result = compareRight (digitRunAt state a) (digitRunAt state b) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end CompareRight

namespace CompareLeft

/-- strnatcmp.c:95-114. `compare_left(a, b)` on the digit runs starting at `a`
and `b`: their comparison as left-aligned digit strings. It reads up to the
end of the shorter run, which must lie in memory. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [a, b] => RunsReadable state a b
    | _ => False
  post := fun args state result final =>
    match args with
    | [a, b] =>
        result = compareLeft (digitRunAt state a) (digitRunAt state b) ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end CompareLeft

namespace Strnatcmp0

/-- strnatcmp.c:117-166. `strnatcmp0(a, b, fold_case)` on two non-null
NUL-terminated strings: their natural-order comparison, case-folded when
`fold_case` is non-zero. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [a, b, _foldCase] =>
        a ≠ 0 ∧ b ≠ 0 ∧ CString state a (cstringAt state a).length ∧
          CString state b (cstringAt state b).length
    | _ => False
  post := fun args state result final =>
    match args with
    | [a, b, foldCase] =>
        result = natCmp (decide (foldCase ≠ 0)) (cstringAt state a) (cstringAt state b) ∧
          final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Strnatcmp0

end LHL.Bench.Clib.Natsort.IntermediateSpecs
