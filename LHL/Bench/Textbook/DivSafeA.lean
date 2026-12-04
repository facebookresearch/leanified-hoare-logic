/-
  Textbook benchmark `divSafeA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `DivSafeAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.DivSafeA

/-- Division behind a guard: `q := x / y`, or `0` when `y = 0`. -/
def mainBody : Cmd :=
  IF (G "y" ==? 0) ("q" ::= 0) ("q" ::= G "x" / G "y")

def program : Program where
  ints := ["x", "y"]
  arrays := []
  procs := [("main", proc [] ["q"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    let σ' := e.state
    (σ.gv "y" = 0 → σ'.lv "q" = 0)
      ∧ (σ.gv "y" ≠ 0 → σ'.lv "q" = σ.gv "x" / σ.gv "y")

end LHL.Bench.Textbook.DivSafeA
