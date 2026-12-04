/-
  Textbook benchmark `swapIdxB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `SwapIdxBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.SwapIdxB

/-- Swap `a[i]` and `a[j]`. -/
def mainBody : Cmd :=
  "t" ::= A "a" (G "i") ;;
  "a"⟦G "i"⟧ ::= A "a" (G "j" + 1) ;;
  "a"⟦G "j" + 1⟧ ::= V "t"

def program : Program where
  ints := ["n", "i", "j"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["t"] mainBody)]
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
  pre := fun σ =>
    LenIs "a" "n" σ
      ∧ 0 ≤ σ.gv "i" ∧ σ.gv "i" < σ.gv "n"
      ∧ 0 ≤ σ.gv "j" ∧ σ.gv "j" < σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    let xs := σ.arr "a"; let ys := σ'.arr "a"
    let i := (σ.gv "i").toNat; let j := (σ.gv "j").toNat
    ys.length = xs.length
      ∧ at! ys i = at! xs j ∧ at! ys j = at! xs i
      ∧ ∀ k, k ≠ i → k ≠ j → at! ys k = at! xs k

end LHL.Bench.Textbook.SwapIdxB
