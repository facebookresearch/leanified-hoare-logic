/-
  Textbook benchmark `arrayMaxB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `ArrayMaxBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.ArrayMaxB

/-- Maximum of `a[0..n)`, into `m`. -/
def mainBody : Cmd :=
  "m" ::= A "a" 0 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "n") (
    WHEN (A "a" (V "i") >? V "m") ("m" ::= A "a" (V "i")) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["m", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

/-- `m` is a maximum of `xs`: attained, and an upper bound. -/
def IsMax (xs : List Int) (m : Int) : Prop := m ∈ xs ∧ ∀ x ∈ xs, x ≤ m

def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ 1 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    IsMax (σ.arr "a") (σ'.lv "m") ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.ArrayMaxB
