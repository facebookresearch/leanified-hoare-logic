/-
  Textbook benchmark `linearSearch`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `LinearSearchWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.LinearSearch

/-- First index holding `key`, or `-1`. Into `idx`. -/
def mainBody : Cmd :=
  "idx" ::= -1 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    WHEN (A "a" (V "i") ==? G "key" &&? V "idx" <? 0) ("idx" ::= V "i") ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n", "key"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["idx", "i"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

/-- `xs[i]`, with `0` outside the range. Only ever used under a bound. -/
abbrev at! (xs : List Int) (i : Nat) : Int := xs.getD i 0

def spec : Spec where
  pre := LenIs "a" "n"
  post := fun σ e =>
    let σ' := e.state
    let xs := σ.arr "a"; let i := σ'.lv "idx"
    ((i = -1 ∧ ∀ x ∈ xs, x ≠ σ.gv "key")
      ∨ (0 ≤ i ∧ i.toNat < xs.length ∧ at! xs i.toNat = σ.gv "key"
          ∧ ∀ j < i.toNat, at! xs j ≠ σ.gv "key"))
    ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.LinearSearch
