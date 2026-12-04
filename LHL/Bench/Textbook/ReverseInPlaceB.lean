/-
  Textbook benchmark `reverseInPlaceB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `ReverseInPlaceBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.ReverseInPlaceB

/-- Reverse `a[0..n)` in place, by converging pointers. -/
def mainBody : Cmd :=
  "lo" ::= 0 ;;
  "hi" ::= G "n" - 1 ;;
  WHILE (V "lo" <? V "hi") (
    ("t" ::= A "a" (V "lo") ;;
     "a"⟦V "lo"⟧ ::= A "a" (V "hi") ;;
     "a"⟦V "hi"⟧ ::= V "t") ;;
    "lo" ::= V "lo" + 1 ;;
    "hi" ::= V "hi" - 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["lo", "hi", "t"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

def spec : Spec where
  pre := LenIs "a" "n"
  post := fun σ e =>
    let σ' := e.state
    σ'.arr "a" = (σ.arr "a").reverse

end LHL.Bench.Textbook.ReverseInPlaceB
