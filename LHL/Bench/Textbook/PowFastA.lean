/-
  Textbook benchmark `powFastA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `PowFastAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.PowFastA

/-- Binary exponentiation. Result in `r`. -/
def mainBody : Cmd :=
  "r" ::= 1 ;;
  "bb" ::= G "b" ;;
  "ee" ::= G "e" ;;
  WHILE (V "ee" >? 1) (
    WHEN (V "ee" % 2 ==? 1) ("r" ::= V "r" * V "bb") ;;
    "bb" ::= V "bb" * V "bb" ;;
    "ee" ::= V "ee" / 2)

def program : Program where
  ints := ["b", "e"]
  arrays := []
  procs := [("main", proc [] ["r", "bb", "ee"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "e" ∧ 0 ≤ σ.gv "b"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "r" = σ.gv "b" ^ (σ.gv "e").toNat

end LHL.Bench.Textbook.PowFastA
