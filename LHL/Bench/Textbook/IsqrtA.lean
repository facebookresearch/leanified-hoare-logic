/-
  Textbook benchmark `isqrtA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `IsqrtAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.IsqrtA

/-- Integer square root by linear search. Result in `r`. -/
def mainBody : Cmd :=
  "r" ::= 0 ;;
  WHILE ((V "r" + 1) * (V "r" + 1) <=? G "n") ("r" ::= V "r" + 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["r"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    let r := σ'.lv "r"
    0 ≤ r ∧ r * r ≤ σ.gv "n" ∧ σ.gv "n" < (r + 1) * (r + 1)

end LHL.Bench.Textbook.IsqrtA
