/-
  Textbook benchmark `gaussSumA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `GaussSumAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.GaussSumA

/-- Gauss sum, into `s`. -/
def mainBody : Cmd :=
  "s" ::= 0 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "n" + 1) (
    "s" ::= V "s" + V "i" ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["s", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    2 * σ'.lv "s" = σ.gv "n" * (σ.gv "n" + 1)

end LHL.Bench.Textbook.GaussSumA
