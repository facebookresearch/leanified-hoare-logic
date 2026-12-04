/-
  Textbook benchmark `matElemB`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `MatElemBWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.MatElemB

/-- Read one cell of a row-major `r × c` matrix, into `v`. -/
def mainBody : Cmd :=
  "v" ::= A "a" (G "j" * G "c" + G "i")

def program : Program where
  ints := ["r", "c", "i", "j"]
  arrays := [("a", G "r" * G "c")]
  procs := [("main", proc [] ["v"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `xs[i]`, with `0` outside the range. Only ever used under a bound. -/
abbrev at! (xs : List Int) (i : Nat) : Int := xs.getD i 0

/-- Reading a matrix stored row-major. -/
abbrev mat (xs : List Int) (cols i j : Nat) : Int := at! xs (i * cols + j)

def spec : Spec where
  pre := fun σ =>
    (σ.arr "a").length = (σ.gv "r" * σ.gv "c").toNat
      ∧ 0 ≤ σ.gv "i" ∧ σ.gv "i" < σ.gv "r"
      ∧ 0 ≤ σ.gv "j" ∧ σ.gv "j" < σ.gv "c"
  post := fun σ e =>
    let σ' := e.state
    σ'.lv "v" = mat (σ.arr "a") (σ.gv "c").toNat (σ.gv "i").toNat (σ.gv "j").toNat
      ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.MatElemB
