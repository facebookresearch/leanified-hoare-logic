/-
  Textbook benchmark `clamp`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `ClampWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Clamp

/-- Clamp `x` to `[lo, hi]`, into `r`. -/
def mainBody : Cmd :=
  "r" ::= G "x" ;;
  WHEN (V "r" <? G "lo") ("r" ::= G "lo") ;;
  WHEN (G "hi" <? V "r") ("r" ::= G "hi")

def program : Program where
  ints := ["x", "lo", "hi"]
  arrays := []
  procs := [("main", proc [] ["r"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => σ.gv "lo" ≤ σ.gv "hi"
  post := fun σ e =>
    let σ' := e.state
    σ.gv "lo" ≤ σ'.lv "r" ∧ σ'.lv "r" ≤ σ.gv "hi"
      ∧ (σ.gv "lo" ≤ σ.gv "x" → σ.gv "x" ≤ σ.gv "hi" → σ'.lv "r" = σ.gv "x")

end LHL.Bench.Textbook.Clamp
