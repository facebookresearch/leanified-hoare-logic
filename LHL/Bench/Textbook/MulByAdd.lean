/-
  Textbook benchmark `mulByAdd`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `MulByAddWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.MulByAdd

/-- Multiplication by repeated addition, into `acc`. -/
def mainBody : Cmd :=
  "acc" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "a") (
    "acc" ::= V "acc" + G "b" ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["a", "b"]
  arrays := []
  procs := [("main", proc [] ["acc", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "a" ∧ 0 ≤ σ.gv "b"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "acc" = σ.gv "a" * σ.gv "b"

end LHL.Bench.Textbook.MulByAdd
