/-
  Textbook benchmark `nestedCountB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `NestedCountBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.NestedCountB

/-- Nested loops counting into `c`. -/
def mainBody : Cmd :=
  "c" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    ("c" ::= 0 ;;
     "j" ::= 0 ;;
     WHILE (V "j" <? G "m") (
       "c" ::= V "c" + 1 ;;
       "j" ::= V "j" + 1)) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n", "m"]
  arrays := []
  procs := [("main", proc [] ["c", "i", "j"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n" ∧ 0 ≤ σ.gv "m"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "c" = σ.gv "n" * σ.gv "m"

end LHL.Bench.Textbook.NestedCountB
