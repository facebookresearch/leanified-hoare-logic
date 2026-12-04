/-
  Textbook benchmark `reverseArr`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `ReverseArrWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.ReverseArr

/-- Reverse `a[0..n)` into `b`. -/
def mainBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    "b"⟦V "i"⟧ ::= A "a" (G "n" - 1 - V "i") ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n"), ("b", G "n")]
  procs := [("main", proc [] ["i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ LenIs "b" "n" σ
  post := fun σ e =>
    let σ' := e.state
    σ'.arr "b" = (σ.arr "a").reverse ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.ReverseArr
