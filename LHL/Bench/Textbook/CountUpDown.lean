/-
  Textbook benchmark `countUpDown`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `CountUpDownWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.CountUpDown

/-- One counter down, one up. -/
def mainBody : Cmd :=
  "x" ::= G "n" ;;
  "y" ::= 0 ;;
  WHILE (V "x" >? 0) (
    "x" ::= V "x" - 1 ;;
    "y" ::= V "y" + 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["x", "y"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "y" = σ.gv "n" ∧ σ'.lv "x" = 0

end LHL.Bench.Textbook.CountUpDown
