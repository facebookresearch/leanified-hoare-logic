/-
  Textbook benchmark `upThenDown`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `UpThenDownWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.UpThenDown

/-- Two loops in sequence, the second undoing the first. -/
def mainBody : Cmd :=
  "x" ::= 0 ;;
  WHILE (V "x" <? G "n") ("x" ::= V "x" + 1) ;;
  "mid" ::= V "x" ;;
  WHILE (V "x" >? 0) ("x" ::= V "x" - 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["x", "mid"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "mid" = σ.gv "n" ∧ σ'.lv "x" = 0

end LHL.Bench.Textbook.UpThenDown
