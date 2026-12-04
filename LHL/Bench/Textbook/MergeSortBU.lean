/-
  Textbook benchmark `mergeSortBU`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `MergeSortBUWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.MergeSortBU

/-- Bottom-up mergesort, with `buf` as the auxiliary array. -/
def mainBody : Cmd :=
  "w" ::= 1 ;;
  WHILE (V "w" <? G "n") (
    "lo" ::= 0 ;;
    WHILE (V "lo" <? G "n") (
      "mid" ::= V "lo" + V "w" ;;
      WHEN (G "n" <? V "mid") ("mid" ::= G "n") ;;
      "hi" ::= V "lo" + 2 * V "w" ;;
      WHEN (G "n" <? V "hi") ("hi" ::= G "n") ;;
      "u" ::= V "lo" ;;
      "v" ::= V "mid" ;;
      "o" ::= V "lo" ;;
      WHILE (V "u" <? V "mid" ||? V "v" <? V "hi") (
        IF (V "hi" <=? V "v" ||? V "u" <? V "mid" &&? A "a" (V "u") <=? A "a" (V "v")) (
          "buf"⟦V "o"⟧ ::= A "a" (V "u") ;;
          "u" ::= V "u" + 1) (
          "buf"⟦V "o"⟧ ::= A "a" (V "v") ;;
          "v" ::= V "v" + 1) ;;
        "o" ::= V "o" + 1) ;;
      "lo" ::= V "lo" + 2 * V "w") ;;
    ("i" ::= 0 ;;
     WHILE (V "i" <? G "n") (
       "a"⟦V "i"⟧ ::= A "buf" (V "i") ;;
       "i" ::= V "i" + 1)) ;;
    "w" ::= 2 * V "w")

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n"), ("buf", G "n")]
  procs := [("main", proc [] ["w", "lo", "mid", "hi", "u", "v", "o", "i"] mainBody)]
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

/-- Bottom-up mergesort also needs a merge buffer of the same length. -/
def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ LenIs "buf" "n" σ
  post := fun σ e =>
    let σ' := e.state
    Sorted (σ'.arr "a") ∧ (σ'.arr "a").Perm (σ.arr "a")

end LHL.Bench.Textbook.MergeSortBU
