/-
  Textbook benchmark `rotateLeft`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `RotateLeftWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.RotateLeft

/-- Rotate `a[0..n)` left by `k` into `b`. -/
def mainBody : Cmd :=
  "kk" ::= G "k" % G "n" ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    "b"⟦V "i"⟧ ::= A "a" ((V "i" + V "kk") % G "n") ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n", "k"]
  arrays := [("a", G "n"), ("b", G "n")]
  procs := [("main", proc [] ["kk", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

def spec : Spec where
  pre := fun σ =>
    LenIs "a" "n" σ ∧ LenIs "b" "n" σ ∧ 1 ≤ σ.gv "n" ∧ 0 ≤ σ.gv "k"
  post := fun σ e =>
    let σ' := e.state
    let xs := σ.arr "a"; let k := (σ.gv "k").toNat % xs.length
    σ'.arr "b" = xs.drop k ++ xs.take k ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.RotateLeft
