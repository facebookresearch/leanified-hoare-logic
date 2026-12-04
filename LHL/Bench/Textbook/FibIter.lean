/-
  Textbook benchmark `fibIter`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `FibIterWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.FibIter

/-- Fibonacci by iteration. On exit `p = F(n-1)` and `c = F(n)`. -/
def mainBody : Cmd :=
  "p" ::= 0 ;;
  "c" ::= 1 ;;
  "i" ::= 1 ;;
  WHILE (V "i" <? G "n") (
    ("t" ::= V "p" + V "c" ;;
     "p" ::= V "c" ;;
     "c" ::= V "t") ;;
    "i" ::= V "i" + 1)

def program : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["p", "c", "i", "t"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- Fibonacci, spelled out. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => let (a, b) := fibPair n; (b, a + b)

/-- `fib 0 = 0`, `fib 1 = 1`. -/
def fib (n : Nat) : Nat := (fibPair n).1

def spec : Spec where
  pre := fun σ => 1 ≤ σ.gv "n"
  post := fun σ e =>
    let σ' := e.state
    let n := (σ.gv "n").toNat
    σ'.lv "p" = Int.ofNat (fib (n - 1)) ∧ σ'.lv "c" = Int.ofNat (fib n)

end LHL.Bench.Textbook.FibIter
