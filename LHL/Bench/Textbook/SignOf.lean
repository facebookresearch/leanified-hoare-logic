/-
  Textbook benchmark `signOf`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `SignOfWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.SignOf

/-- Sign, into `s`. -/
def mainBody : Cmd :=
  IF (G "x" <? 0) ("s" ::= -1) (IF (G "x" ==? 0) ("s" ::= 0) ("s" ::= 1))

def program : Program where
  ints := ["x"]
  arrays := []
  procs := [("main", proc [] ["s"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    let σ' := e.state
    (σ.gv "x" < 0 → σ'.lv "s" = -1)
      ∧ (σ.gv "x" = 0 → σ'.lv "s" = 0)
      ∧ (0 < σ.gv "x" → σ'.lv "s" = 1)

end LHL.Bench.Textbook.SignOf
