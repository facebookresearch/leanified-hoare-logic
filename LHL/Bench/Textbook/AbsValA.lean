/-
  Textbook benchmark `absValA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `AbsValAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.AbsValA

/-- Absolute value, into `r`. -/
def mainBody : Cmd :=
  IF (G "x" <? 0) ("r" ::= -G "x") ("r" ::= G "x")

def program : Program where
  ints := ["x"]
  arrays := []
  procs := [("main", proc [] ["r"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    let σ' := e.state
    0 ≤ σ'.lv "r" ∧ (σ'.lv "r" = σ.gv "x" ∨ σ'.lv "r" = -σ.gv "x")

end LHL.Bench.Textbook.AbsValA
