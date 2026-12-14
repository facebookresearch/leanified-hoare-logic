-- Copyright (c) Meta Platforms, Inc. and affiliates.
--
-- Licensed under the Apache License, Version 2.0 (the "License");
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--
--     http://www.apache.org/licenses/LICENSE-2.0
--
-- Unless required by applicable law or agreed to in writing, software
-- distributed under the License is distributed on an "AS IS" BASIS,
-- WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
-- See the License for the specific language governing permissions and
-- limitations under the License.

/-
  Regression tests of the vcgen tactics (`LHL/Vcgen/VcgenHelpers.lean`):
  hypothesis names, `vc_entry`, the bit-vector operators in `vc_gen`, the
  walk's own hypotheses (a user hypothesis is never rewritten, substituted
  away or taken for a frame), the frames of loops and cuts (relative to
  the state where they start), the arity check of contracts, `vc_arith`'s
  per-conjunct budget.
  Run: `lake env lean LHL/Tests/VcgenTactics.lean` (no output: all pass).
-/
import LHL.Vcgen.VcgenHelpers

namespace LHL.Tests.VcgenTactics

open LHL LHL.Vcgen

/-- `s := a[0] + a[1]` over a two-cell array `a` sized by `n`. -/
def prog : Program where
  ints := ["n"]
  arrays := [("a", G "n"), ("b", 3)]
  procs := [("main", proc [] ["s"] ("s" ::= A "a" 0 + A "a" 1))]
  main := "main"

def spec : Spec where
  pre := fun σ => σ.gv "n" = 2 ∧ 0 ≤ σ.gv "n"
  post := fun _ _ => True

/-- Names: `hentry` (the entry state), `hpre`, `hpre_1` (the
    precondition, curried); `vc_split` adds the entry facts `hloc` and
    `hlen_a`, `hlen_b` (as `vc_entry`) and keeps `hentry`; `vc_entry`
    then clears it and adds nothing.  The two reads give two
    `assign1.in_bounds` goals, numbered `c1.assign1.in_bounds`,
    `c2.assign1.in_bounds` (and `case assign1.in_bounds` takes the first). -/
example : MainVC prog [] spec [] := by
  vc_gen [prog, spec]
  vc_split
  case c2.assign1.in_bounds => omega
  case assign1.in_bounds =>
    guard_hyp hentry
    guard_hyp hpre : σ₀.glob.vars "n" = 2
    guard_hyp hpre_1 : 0 ≤ σ₀.glob.vars "n"
    guard_hyp hloc : ∀ x, σ₀.loc x = 0
    guard_hyp hlen_a : (σ₀.glob.arrs "a").length = (σ₀.glob.vars "n").toNat
    guard_hyp hlen_b : (σ₀.glob.arrs "b").length = (3 : Int).toNat
    vc_entry
    fail_if_success guard_hyp hentry
    fail_if_success guard_hyp hloc_1
    omega
  all_goals omega

-- The entry hypothesis prints without the program it unfolds.
/--
trace: σ₀ : State
hentry : IsEntryState ⋯ σ₀
hpre : σ₀.glob.vars { name := "n" } = 2
⊢ 0 < (σ₀.glob.arrs { name := "a" }).length
-/
#guard_msgs in
example : MainVC prog [] spec [] := by
  vc_gen [prog, spec]
  vc_split
  case assign1.in_bounds =>
    clear hpre_1 hlen_a hlen_b hloc
    trace_state
    vc_entry
    omega
  all_goals omega

/-- A loop that writes `i` only: the frame `wframe1_glob` is rewritten
    into the walk's hypotheses. -/
def loopProg : Program where
  ints := ["n"]
  arrays := []
  procs := [("main", proc [] ["i"] ("i" ::= 0 ;; WHILE (V "i" <? 7) ("i" ::= V "i" + 1)))]
  main := "main"

def loopInv : Inv := fun _ σ => 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ 7

set_option linter.unusedVariables false in
/-- A hypothesis of the user's is left alone: not simplified by the
    walk (`hu`: `upd` is not unfolded in it), and not used as a frame
    although its name starts with `frame` (`frameOk` would rewrite the
    `7` of the invariant). -/
example (hu : upd (fun _ => (0 : Int)) ("x" : Var) 1 "x" = 1) (frameOk : (7 : Int) = 8) :
    MainVC loopProg [] ⟨fun _ => True, fun _ _ => True⟩ [loopInv] := by
  vc_gen [loopProg, loopInv]
  vc_intros
  all_goals guard_hyp hu : upd (fun _ => (0 : Int)) ("x" : Var) 1 "x" = 1
  case while1.inductive =>
    guard_hyp inv1_2 : σw1.loc "i" ≤ 7
    omega
  all_goals omega

/-- `n := g + 2` before a loop that reads `n` but writes only `i`, then
    `assert n = g + 2`. -/
def preLoopProg : Program where
  ints := ["g"]
  arrays := []
  procs := [("main", proc [] ["i", "n"]
    ("n" ::= G "g" + 2 ;; "i" ::= 0 ;;
     WHILE (V "i" <? V "n") ("i" ::= V "i" + 1) ;;
     ASSERT (V "n" ==? G "g" + 2)))]
  main := "main"

/-- The invariant says nothing of `n`. -/
def preLoopInv : Inv := fun _ σ => 0 ≤ σ.loc "i"

/-- The loop's frame is relative to the loop's entry: `n`, set before
    the loop and not written in it, is known in the body (`wframe1_n`,
    rewritten into the guard) and after the loop (the `assert` is closed
    by `vc_split`) without being stated in the invariant. -/
example : MainVC preLoopProg [] ⟨fun _ => True, fun _ _ => True⟩ [preLoopInv] := by
  vc_gen [preLoopProg, preLoopInv]
  vc_split
  case while1.inductive =>
    guard_hyp wframe1_n : σw1.loc "n" = σ₀.glob.vars "g" + 2
    guard_hyp wframe1_glob : σw1.glob = σ₀.glob
    guard_hyp guard1 : σw1.loc "i" < σ₀.glob.vars "g" + 2
    omega

/-- `n := 7` before a conditional with a cut that speaks of `x` only. -/
def cutProg : Program where
  ints := ["g"]
  arrays := []
  procs := [("main", proc [] ["x", "n"]
    ("n" ::= 7 ;; IF (G "g" >? 0) ("x" ::= 1) ("x" ::= 2) ;;
     ASSERT (V "n" ==? 7) ;; ASSERT (V "x" <=? 2)))]
  main := "main"

/-- A cut's frame is relative to the conditional's entry: `n` is known
    after the cut (`frame1_n`, the first `assert` is closed). -/
example : MainVC cutProg [] ⟨fun _ => True, fun _ _ => True⟩ []
    [some fun _ σ => 1 ≤ σ.loc "x" ∧ σ.loc "x" ≤ 2] := by
  vc_gen [cutProg]
  vc_split
  case assert2 =>
    guard_hyp frame1_n : σc1.loc "n" = 7
    exact cut1.2

def bvProg : Program where
  ints := ["g"]
  arrays := []
  procs := [("main", proc [] ["t"]
    ("t" ::= BV.compl 8 (G "g") ;; ASSERT (BV.ule 8 (V "t") (G "g"))))]
  main := "main"

/-- `vc_gen` states bit-vector operators and comparisons as `Int`
    formulas (`LHL.Lib.bvUnop_not`, `LHL.Lib.bvCmp_ule`). -/
example : MainVC bvProg [] ⟨fun σ => σ.gv "g" = 200, fun _ _ => True⟩ [] := by
  vc_gen [bvProg]
  vc_split
  case assert1 =>
    guard_target =ₛ (256 - 1 - σ₀.glob.vars "g" % 256) % 256 ≤ σ₀.glob.vars "g" % 256
    omega

/-! ### Calls: contracts on `args[k]?.getD 0`, and framed contracts -/

/-- `setx(v)` writes the global `x` only; `main` sets `y`, calls it and
    returns. -/
def callProg : Program where
  ints := ["x", "y"]
  arrays := []
  procs := [("setx", proc ["v"] [] (G "x" ::= V "v" + 1)),
    ("main", proc [] [] (G "y" ::= 5 ;; CALL "setx" [G "y"]))]
  main := "main"

/-- The contract reads the argument as `args[0]?.getD 0` (no `∃ p, args
    = [p]`), and frames everything but `x`. -/
def setxSpec : Contract :=
  Contract.framed ["x"] []
    (.void (fun _ => True) (fun (_, args) γ' => γ'.vars "x" = args[0]?.getD 0 + 1))

def callAnn : Annots := [("setx", { spec := setxSpec })]

/-- In the callee: the parameter reads `args[0]?.getD 0`; the frame is a
    goal (`CallFrame`), proved like any other. -/
example : ProcsVC callProg callAnn := by
  vc_gen [callProg, callAnn, setxSpec, Contract.void]
  vc_split
  -- the contract's own postcondition is closed on the way; the frame is left
  case setx.post =>
    guard_target =ₛ (if g = { name := "x" } then b[0]?.getD 0 + 1 else a.vars g) = a.vars g
    split <;> simp_all

/-- In the caller: `cframe1_1` (every scalar but `x` unchanged by the
    call) is rewritten into the goal, so `y` after the call is `5`
    without further proof: `vc_split` leaves nothing. -/
example : MainVC callProg callAnn ⟨fun _ => True, fun _ e => e.state.glob.vars "y" = 5⟩ [] := by
  vc_gen [callProg, callAnn, setxSpec, Contract.void]
  vc_split

/-! ### The arity check -/

/-- `inc(v)` returns `v + 1`; `main` calls it with one argument. -/
def incProg : Program where
  ints := []
  arrays := []
  procs := [("inc", proc ["v"] [] (RETURN (V "v" + 1))),
    ("main", proc [] ["r"] ("r" ::= CALL "inc" [3] ;; ASSERT (V "r" ==? 4)))]
  main := "main"

/-- The contract does not state the number of arguments, but its
    postcondition needs it (`args = [p]`). -/
def incSpec : Contract :=
  .returning (fun _ => True) (fun (_, args) v _ => ∃ p, args = [p] ∧ v = p + 1)

def incAnn : Annots := [("inc", { spec := incSpec })]

/-- The body may assume as many arguments as parameters (`hpre`). -/
example : ProcsVC incProg incAnn := by
  vc_gen [incProg, incAnn, incSpec, Contract.returning]
  vc_split
  case inc.ret1 =>
    guard_hyp hpre : b.length = 1
    match b, hpre with
    | [p], _ => exact ⟨p, rfl, rfl⟩

/-- A call with the declared number of arguments: the check is closed by
    `vc_gen`. -/
example : MainVC incProg incAnn ⟨fun _ => True, fun _ _ => True⟩ [] := by
  vc_gen [incProg, incAnn, incSpec, Contract.returning]
  vc_split
  case assert1 => rfl

def incBadProg : Program where
  ints := []
  arrays := []
  procs := [("inc", proc ["v"] [] (RETURN (V "v" + 1))),
    ("main", proc [] ["r"] ("r" ::= CALL "inc" [3, 4]))]
  main := "main"

/-- With two arguments the call's check is `2 = 1` (provable here only
    from the absurd hypothesis `h`). -/
example (h : (2 : Nat) = 1) : MainVC incBadProg incAnn ⟨fun _ => True, fun _ _ => True⟩ [] := by
  vc_gen [incBadProg, incAnn, incSpec, Contract.returning]
  intro σ₀ _
  guard_target =ₛ At "call" 1 (Lbl "pre" (2 = 1))
  exact h

/-- `arity := false` drops the check: the call is checked against the
    contract alone (whose postcondition then admits no exit). -/
example : MainVC incBadProg [("inc", { spec := incSpec, arity := false })]
    ⟨fun _ => True, fun _ _ => True⟩ [] := by
  vc_gen [incBadProg, incSpec, Contract.returning]

/-! ### Short-circuit tests: the rest stated once -/

/-- Find the first zero of `a[0..n)`: the test `i < n && a[i] != 0` reads
    `a[i]` only when `i < n`. -/
def scanProg : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["i"]
    ("i" ::= 0 ;; WHILE (V "i" <? G "n" &&? A "a" (V "i") !=? 0) ("i" ::= V "i" + 1) ;;
     ASSERT (V "i" <=? G "n")))]
  main := "main"

def scanInv : Inv := fun σ₀ σ => 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n"

/-- One goal per obligation whichever operand decides the test: the
    read's bounds are a goal of their own (`while1.in_bounds`, under the
    first operand), the exit (`assert1`) and the body (`while1.inductive`)
    are stated once, of `i < n ∧ a[i] ≠ 0` and its negation `¬ i < n ∨
    (i < n ∧ a[i] = 0)` (the read is meaningful only when `i < n`). -/
example : MainVC scanProg [] ⟨fun σ => 0 ≤ σ.gv "n", fun _ _ => True⟩
    [scanInv] := by
  vc_gen [scanProg, scanInv]
  vc_intros
  case while1.in_bounds =>
    guard_hyp h : σw1.loc "i" < σ₀.glob.vars "n"
    vc_entry
    omega
  case c1.while1.inductive =>
    guard_hyp guard1_1 : σw1.loc "i" < σ₀.glob.vars "n"
    guard_hyp guard1_2 : ¬(σ₀.glob.arrs "a")[(σw1.loc "i").toNat]?.getD 0 = 0
    omega
  case c2.while1.inductive => omega
  case assert1 =>
    guard_hyp guard1 : σ₀.glob.vars "n" ≤ σw1.loc "i" ∨
      σw1.loc "i" < σ₀.glob.vars "n" ∧ (σ₀.glob.arrs "a")[(σw1.loc "i").toNat]?.getD 0 = 0
    omega
  all_goals omega

/-! ### `vc_arith [lemmas]`: more shared lemmas for `grind` -/

example (l : List Int) (i : Nat) (h : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l[i]?.getD 0 ∧ 0 ≤ (i : Int) := by
  vc_arith [LHL.Lib.sum_take_succ]

end LHL.Tests.VcgenTactics
