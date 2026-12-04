/-
  Textbook benchmark `sum01`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `Sum01Wf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Sum01

/-- A counter `sn` advancing by 2 per step. -/
def mainBody : Cmd :=
  "sn" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    "sn" ::= V "sn" + 2 ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["sn", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "sn" = 2 * σ.gv "n"

end LHL.Bench.Textbook.Sum01
