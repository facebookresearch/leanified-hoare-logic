/-
  Textbook benchmark `majority`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `MajorityWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Majority

/-- Boyer–Moore majority vote. Candidate in `cand`. -/
def mainBody : Cmd :=
  "cand" ::= 0 ;;
  "cnt" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    IF (V "cnt" ==? 0) (
      "cand" ::= A "a" (V "i") ;;
      "cnt" ::= 1) (
      IF (A "a" (V "i") ==? V "cand") ("cnt" ::= V "cnt" + 1) ("cnt" ::= V "cnt" - 1)) ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["cand", "cnt", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ 1 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    let xs := σ.arr "a"
    (∀ x ∈ xs, 2 * xs.count x > xs.length → x = σ'.lv "cand") ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.Majority
