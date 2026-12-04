/-
  Textbook benchmark `twoSpeeds`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `TwoSpeedsWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.TwoSpeeds

/-- Two counters advancing at different rates. -/
def mainBody : Cmd :=
  "x" ::= 0 ;;
  "y" ::= 0 ;;
  WHILE (V "x" <? G "n") (
    "x" ::= V "x" + 1 ;;
    "y" ::= V "y" + 3)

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
    σ'.lv "y" = 3 * σ.gv "n"

end LHL.Bench.Textbook.TwoSpeeds
