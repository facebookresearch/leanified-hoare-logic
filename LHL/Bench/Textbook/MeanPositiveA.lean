/-
  Textbook benchmark `meanPositiveA`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `MeanPositiveAWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.MeanPositiveA

/-- Mean of the strictly positive entries of `a[0..n)`, into `m`. -/
def mainBody : Cmd :=
  "cnt" ::= 0 ;;
  "tot" ::= 0 ;;
  ("i" ::= 0 ;;
   WHILE (V "i" <? G "n") (
     WHEN (A "a" (V "i") >? 0) (
       "cnt" ::= V "cnt" + 1 ;;
       "tot" ::= V "tot" + A "a" (V "i")) ;;
     "i" ::= V "i" + 1)) ;;
  "m" ::= V "tot" / (V "cnt" - 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["cnt", "tot", "i", "m"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

def spec : Spec where
  pre := fun σ =>
    LenIs "a" "n" σ ∧ 1 ≤ σ.gv "n" ∧ ∃ x ∈ σ.arr "a", 0 < x
  post := fun σ e =>
    let σ' := e.state
    let pos := (σ.arr "a").filter (0 < ·)
    let tot := pos.sum
    let cnt := Int.ofNat pos.length
    σ'.lv "m" * cnt ≤ tot ∧ tot < (σ'.lv "m" + 1) * cnt ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.MeanPositiveA
