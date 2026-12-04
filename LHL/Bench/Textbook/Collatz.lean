/-
  Textbook benchmark `collatz`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `CollatzWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Collatz

/-- Collatz under a step budget. Final value in `v`, iterations in `steps`. -/
def mainBody : Cmd :=
  "v" ::= G "n" ;;
  "steps" ::= 0 ;;
  WHILE (V "v" !=? 1 &&? V "steps" <? G "budget") (
    IF (V "v" % 2 ==? 0) ("v" ::= V "v" / 2) ("v" ::= 3 * V "v" + 1) ;;
    "steps" ::= V "steps" + 1)

def program : Program where
  ints := ["n", "budget"]
  arrays := []
  procs := [("main", proc [] ["v", "steps"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 1 ≤ σ.gv "n" ∧ 0 ≤ σ.gv "budget"
  post := fun σ e =>
    let σ' := e.state
    1 ≤ σ'.lv "v"
      ∧ 0 ≤ σ'.lv "steps" ∧ σ'.lv "steps" ≤ σ.gv "budget"
      ∧ (σ'.lv "v" = 1 ∨ σ'.lv "steps" = σ.gv "budget")

end LHL.Bench.Textbook.Collatz
