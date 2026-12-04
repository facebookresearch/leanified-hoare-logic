/-
  Textbook benchmark `selectionSortA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `SelectionSortAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.SelectionSortA

/-- Selection sort of `a[0..n)`, in place. -/
def mainBody : Cmd :=
  "p" ::= 0 ;;
  WHILE (V "p" <? G "n") (
    ("mn" ::= V "p" + 1 ;;
     ("q" ::= V "p" + 1 ;;
      WHILE (V "q" <? G "n") (
        WHEN (A "a" (V "mn") >? A "a" (V "q")) ("mn" ::= V "q") ;;
        "q" ::= V "q" + 1)) ;;
     "t" ::= A "a" (V "p") ;;
     "a"⟦V "p"⟧ ::= A "a" (V "mn") ;;
     "a"⟦V "mn"⟧ ::= V "t") ;;
    "p" ::= V "p" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["p", "mn", "q", "t"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

/-- Non-decreasing. -/
def Sorted (xs : List Int) : Prop := xs.Pairwise (· ≤ ·)

/-- The contract of all ten sorts. `mergeSortBU` and `quickSortIter` also need
their scratch array, and say so in their own specifications below. -/
def spec : Spec where
  pre := LenIs "a" "n"
  post := fun σ e =>
    let σ' := e.state
    Sorted (σ'.arr "a") ∧ (σ'.arr "a").Perm (σ.arr "a")

end LHL.Bench.Textbook.SelectionSortA
