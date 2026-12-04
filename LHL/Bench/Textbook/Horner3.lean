/-
  Textbook benchmark `horner3`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `Horner3Wf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Horner3

/-- Horner evaluation of `c₂x² + c₁x + c₀`, into `r`. -/
def mainBody : Cmd :=
  "r" ::= (G "c2" * G "x" + G "c1") * G "x" + G "c0"

def program : Program where
  ints := ["x", "c0", "c1", "c2"]
  arrays := []
  procs := [("main", proc [] ["r"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun _ => True
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "r" = σ.gv "c2" * σ.gv "x" * σ.gv "x" + σ.gv "c1" * σ.gv "x" + σ.gv "c0"

end LHL.Bench.Textbook.Horner3
