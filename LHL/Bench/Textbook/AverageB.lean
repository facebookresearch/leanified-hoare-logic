/-
  Textbook benchmark `averageB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `AverageBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.AverageB

/-- Integer average of `a[0..n)`: quotient in `m`, remainder in `r`. -/
def mainBody : Cmd :=
  "s" ::= 0 ;;
  ("i" ::= 0 ;;
   WHILE (V "i" <? G "n") (
     "s" ::= V "s" + A "a" (V "i") ;;
     "i" ::= V "i" + 1)) ;;
  "m" ::= (V "s" + G "n" - 1) / G "n" ;;
  "r" ::= V "s" - V "m" * G "n"

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["s", "i", "m", "r"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ 1 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    let s := (σ.arr "a").sum
    σ'.lv "m" * σ.gv "n" + σ'.lv "r" = s
      ∧ 0 ≤ σ'.lv "r" ∧ σ'.lv "r" < σ.gv "n"
      ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.AverageB
