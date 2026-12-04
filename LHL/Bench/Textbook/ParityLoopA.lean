/-
  Textbook benchmark `parityLoopA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `ParityLoopAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.ParityLoopA

/-- A loop with a conditional, counting into `e` and `o`. -/
def mainBody : Cmd :=
  "e" ::= 0 ;;
  "o" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    IF (V "i" % 2 ==? 0) ("e" ::= V "e" + 1) ("o" ::= V "o" + 1) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["e", "o", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "e" = (σ.gv "n" + 1) / 2 ∧ σ'.lv "o" = σ.gv "n" / 2
      ∧ σ'.lv "e" + σ'.lv "o" = σ.gv "n"

end LHL.Bench.Textbook.ParityLoopA
