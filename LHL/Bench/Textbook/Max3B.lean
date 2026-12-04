/-
  Textbook benchmark `max3B`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `Max3BWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Max3B

/-- Largest of three, into `m`. -/
def mainBody : Cmd :=
  "m" ::= G "x" ;;
  WHEN (G "x" <? G "y") ("m" ::= G "y") ;;
  WHEN (G "y" <? G "z") ("m" ::= G "z")

def program : Program where
  ints := ["x", "y", "z"]
  arrays := []
  procs := [("main", proc [] ["m"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `m` is a maximum of `xs`: attained, and an upper bound. -/
def IsMax (xs : List Int) (m : Int) : Prop := m ∈ xs ∧ ∀ x ∈ xs, x ≤ m

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    let σ' := e.state
    IsMax [σ.gv "x", σ.gv "y", σ.gv "z"] (σ'.lv "m")

end LHL.Bench.Textbook.Max3B
