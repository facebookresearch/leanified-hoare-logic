/-
  Textbook benchmark `sieve`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `SieveWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.Sieve

/-- Sieve of Eratosthenes: `isP[i] = 1` iff `i` is prime, for `i < n`. -/
def mainBody : Cmd :=
  ("i" ::= 0 ;;
   WHILE (V "i" <? G "n") (
     "isP"⟦V "i"⟧ ::= 1 ;;
     "i" ::= V "i" + 1)) ;;
  "isP"⟦0⟧ ::= 0 ;;
  "isP"⟦1⟧ ::= 0 ;;
  "p" ::= 2 ;;
  WHILE (V "p" * V "p" <? G "n") (
    WHEN (A "isP" (V "p") ==? 1) (
      "q" ::= V "p" * V "p" ;;
      WHILE (V "q" <? G "n") (
        "isP"⟦V "q"⟧ ::= 0 ;;
        "q" ::= V "q" + V "p")) ;;
    "p" ::= V "p" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("isP", G "n")]
  procs := [("main", proc [] ["i", "p", "q"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

/-- `k` is a prime. Spelled out rather than imported, so the statement is
self-contained. -/
def Prime (k : Int) : Prop := 2 ≤ k ∧ ∀ d, 1 < d → d < k → ¬ (d ∣ k)

/-- `xs[i]`, with `0` outside the range. Only ever used under a bound. -/
abbrev at! (xs : List Int) (i : Nat) : Int := xs.getD i 0

def spec : Spec where
  pre := fun σ => LenIs "isP" "n" σ ∧ 2 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    let n := (σ.gv "n").toNat
    (σ'.arr "isP").length = n
      ∧ ∀ i < n, (at! (σ'.arr "isP") i = 1 ↔ Prime (Int.ofNat i))

end LHL.Bench.Textbook.Sieve
