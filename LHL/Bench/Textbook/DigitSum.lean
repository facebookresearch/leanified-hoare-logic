/-
  Textbook benchmark `digitSum`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `DigitSumWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.DigitSum

/-- Sum of the base-10 digits. Result in `s`. -/
def mainBody : Cmd :=
  "v" ::= G "n" ;;
  "s" ::= 0 ;;
  WHILE (V "v" >? 0) (
    "s" ::= V "s" + V "v" % 10 ;;
    "v" ::= V "v" / 10)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["v", "s"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Sum of the base-10 digits, spelled out on the spot. -/
def digitsSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 10 + digitsSum ((n + 1) / 10)
decreasing_by omega

def spec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "s" = Int.ofNat (digitsSum (σ.gv "n").toNat)

end LHL.Bench.Textbook.DigitSum
