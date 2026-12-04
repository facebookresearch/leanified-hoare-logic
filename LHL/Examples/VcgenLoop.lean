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
  A loop over an array with a conditional store, proved in the vcgen
  method with one invariant and one cut.  The program clips every entry
  of `a[0..n)` above `t` to `t`.

  * `vc_gen` gets the program, its body, the specification and the
    annotations, nothing else; the invariant and the cut are written
    with `getD`, the form the generator gives array reads.
  * The cut after the `WHEN` states what holds after the conditional
    (`a[0..i]` clipped): the rest of the iteration is generated once, not
    once per branch, and each branch has one goal (`if1.cut.then`,
    `if1.cut.else`).
  * The frames are free: the invariant never says that `n`, `t` or the
    array length are unchanged (`wframe1_n`, `frame1_n`, …), and
    `vc_intros` adds the entry facts (`hlen_a`).
-/

import LHL.Vcgen.VcgenHelpers

namespace LHL.Vcgen.Examples.Loop

open LHL LHL.Vcgen

/-- Clip `a[0..n)` to `t` in place. -/
def clipBody : Cmd :=
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    WHEN (A "a" (V "i") >? G "t") ("a"⟦V "i"⟧ ::= G "t") ;;
    "i" ::= V "i" + 1)

def clipProg : Program where
  ints := ["n", "t"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] ["i"] clipBody)]
  main := "main"

/-- Every entry is the old one clipped to `t`. -/
def clipSpec : Spec where
  pre := fun σ => 0 ≤ σ.gv "n"
  post := fun σ₀ e =>
    (e.state.arr "a").length = (σ₀.arr "a").length ∧
    ∀ k : Nat, k < (σ₀.arr "a").length →
      (e.state.arr "a")[k]?.getD 0 = min ((σ₀.arr "a")[k]?.getD 0) (σ₀.gv "t")

/-- `a[0..i)` is clipped, `a[i..)` untouched. -/
def clipInv : Inv := fun σ₀ σ =>
  let a₀ := σ₀.glob.arrs "a"
  let a := σ.glob.arrs "a"
  0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧ a.length = a₀.length ∧
  ∀ k : Nat, k < a₀.length →
    a[k]?.getD 0 = if k < σ.loc "i" then min (a₀[k]?.getD 0) (σ₀.glob.vars "t") else a₀[k]?.getD 0

/-- After the conditional: `a[0..i]` is clipped. -/
def clipCut : Inv := fun σ₀ σ =>
  let a₀ := σ₀.glob.arrs "a"
  let a := σ.glob.arrs "a"
  a.length = a₀.length ∧
  ∀ k : Nat, k < a₀.length →
    a[k]?.getD 0 = if k ≤ σ.loc "i" then min (a₀[k]?.getD 0) (σ₀.glob.vars "t") else a₀[k]?.getD 0

theorem clip_vc : MainVC clipProg [] clipSpec [clipInv] [some clipCut] := by
  vc_gen [clipProg, clipBody, clipSpec, clipInv, clipCut]
  vc_intros
  vc_arith
  -- `vc_arith` leaves the store's branch: entry `i` becomes `t`, the
  -- others are as before
  case if1.cut.then =>
    have := inv1_4 k h
    rw [LHL.Lib.getD_set]
    split <;> grind

theorem clip_provable : ProgramProvable clipSpec clipProg := .of_main clip_vc

end LHL.Vcgen.Examples.Loop
