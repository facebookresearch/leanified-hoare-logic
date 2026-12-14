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
  On-the-fly garbage collection after Dijkstra, Lamport, Martin, Scholten
  and Steffens, "On-the-fly garbage collection: an exercise in
  cooperation" (CACM 21(11), 1978): two programs, `gcCoarse` and `gcFine`,
  each a mutator beside a collector, and their specification.  Global
  scalars are `G "M"`, `G "R"`; every other scalar is local to its thread.

  ## The memory

  `M` nodes `0 … M-1`, each with a left and a right successor (arrays
  `left`, `right`) and a colour (`col`: 0 white, 1 grey, 2 black).  The
  roots are `0 … R-1`: `NIL = 0`, whose edges stand for missing ones, and
  `FREE = 1`, from whose left edge the free list hangs.  `M` and `R` are
  inputs, written by nobody.

  ## Reachability in the program

  The mutator may only redirect an edge of a reachable node towards a
  reachable node, and the collector checks that it appends only garbage.
  Both compute reachability inside an atomic block with `reachCode`, a
  sequential loop nest, each thread marking into its own scratch array
  (`mreach`, `creach`).  No procedure is involved: `procs = []`.

  ## The programs

  The coarse-grained solution of the paper's §5 (`mutatorCoarse`,
  `collectorCoarse`) and the fine-grained one of §6 (`mutatorFine`,
  `collectorFine`), the paper's atomic operations as atomic blocks,
  everything else one statement per step.  The mutator chooses its edge
  and target by `havoc`; a choice the paper's mutator could not make is a
  step that does nothing.  The collector `fail`s (`assert false`) if it
  appends a reachable node or meets a grey node while appending.

  ## The specification

  Safety: from the entry states `pre` admits, no interleaving faults
  (postcondition `True`).

  Benchmark vocabulary: definitions only, no theorem.
-/
import LHLConc.Notation

namespace LHL.Conc.Programs.OnTheFlyGC

open LHL LHL.Conc

/-! ## Names -/

abbrev white : Int := 0
abbrev grey : Int := 1
abbrev black : Int := 2

/-- The root standing for a missing edge. -/
abbrev NIL : Int := 0
/-- The root of the free list, which hangs off its left edge. -/
abbrev FREE : Int := 1

def M : Expr := G "M"
def R : Expr := G "R"

/-! ## Reachability -/

/-- Mark in `a` the nodes reachable from the roots: clear it, mark the
    roots, then `M` rounds of marking the successors of every marked node
    (a path to a node has fewer than `M` edges).  Uses the locals `rj`
    and `rr`. -/
def reachCode (a : GAVar) : Cmd :=
  "rj" ::= 0 ;;
  WHILE (V "rj" <? M) (a⟦V "rj"⟧ ::= 0 ;; "rj" ::= V "rj" + 1) ;;
  "rj" ::= 0 ;;
  WHILE (V "rj" <? R) (a⟦V "rj"⟧ ::= 1 ;; "rj" ::= V "rj" + 1) ;;
  "rr" ::= 0 ;;
  WHILE (V "rr" <? M) (
    "rj" ::= 0 ;;
    WHILE (V "rj" <? M) (
      WHEN (A a (V "rj") ==? 1) (
        a⟦A "left" (V "rj")⟧ ::= 1 ;;
        a⟦A "right" (V "rj")⟧ ::= 1) ;;
      "rj" ::= V "rj" + 1) ;;
    "rr" ::= V "rr" + 1)

/-! ## Atomic operations -/

/-- Shading node `e`: grey if white, unchanged otherwise. -/
def shade (e : Expr) : Cmd := WHEN (A "col" e ==? .lit white) ("col"⟦e⟧ ::= .lit grey)

/-- M2.1's body: shade the target of the previously redirected edge
    `(pn, ps)` (left if `ps = 0`), read into `u`. -/
def shadePrev : Cmd :=
  IF (V "ps" ==? 0) ("u" ::= A "left" (V "pn")) ("u" ::= A "right" (V "pn")) ;;
  shade (V "u")

/-- Redirect the chosen edge `(n, s)` towards `t`, and remember it as the
    previously redirected edge. -/
def redirect : Cmd :=
  IF (V "s" ==? 0) ("left"⟦V "n"⟧ ::= V "t") ("right"⟦V "n"⟧ ::= V "t") ;;
  "pn" ::= V "n" ;;
  "ps" ::= V "s"

/-- The chosen source `n` and target `t` are nodes, and reachable by the
    marks in `mreach` (the side `s` is any value: `0` left, else right). -/
def chosenOk : BExpr :=
  (0 <=? V "n") &&? (V "n" <? M) &&? (0 <=? V "t") &&? (V "t" <? M) &&?
    (A "mreach" (V "n") ==? 1) &&? (A "mreach" (V "t") ==? 1)

/-- M2.2's body: redirect the chosen edge if the paper's mutator could. -/
def redirectIfOk : Cmd := reachCode "mreach" ;; WHEN chosenOk redirect

/-- The mutator's nondeterministic choice of an edge `(n, s)` and a
    target `t`. -/
def choose : Cmd := HAVOC "n" ;; HAVOC "s" ;; HAVOC "t"

/-- Appending node `i` to the free list (Note 2). -/
def append : Cmd :=
  "left"⟦V "i"⟧ ::= A "left" (.lit FREE) ;;
  "right"⟦V "i"⟧ ::= .lit NIL ;;
  "left"⟦.lit FREE⟧ ::= V "i"

/-- The appending phase's white case, with CC2's check: node `i` must be
    garbage, else `fail`. -/
def appendChecked : Cmd :=
  reachCode "creach" ;; IF (A "creach" (V "i") ==? 1) FAIL append

/-! ## The mutator -/

/-- The previously redirected edge starts as `NIL`'s left edge (Note 5). -/
def mutInit : Cmd := "pn" ::= .lit NIL ;; "ps" ::= 0

/-- §5: repeatedly, M2 = ⟨shade the previous target, and redirect⟩. -/
def mutatorCoarse : CCmd :=
  CMD mutInit ;;; CWHILE .tt (CMD choose ;;; ATOMIC (shadePrev ;; redirectIfOk))

/-- §6: repeatedly, M2.1 then M2.2. -/
def mutatorFine : CCmd :=
  CMD mutInit ;;; CWHILE .tt (ATOMIC shadePrev ;;; CMD choose ;;; ATOMIC redirectIfOk)

/-! ## The collector -/

/-- "shade all roots", one root per step. -/
def shadeRoots : CCmd :=
  CMD ("i" ::= 0) ;;;
  CWHILE (V "i" <? R) (ATOMIC (shade (V "i")) ;;; CMD ("i" ::= V "i" + 1))

/-- The marking cycle, `C1` the action on a grey node `i`. -/
def markingCycle (C1 : CCmd) : CCmd :=
  CMD ("i" ::= 0 ;; "k" ::= M) ;;;
  CWHILE (0 <? V "k") (
    CMD ("c" ::= A "col" (V "i")) ;;;
    CIF (V "c" ==? .lit grey) (CMD ("k" ::= M) ;;; C1) (CMD ("k" ::= V "k" - 1)) ;;;
    CMD ("i" ::= (V "i" + 1) % M))

/-- §4's C1, one atomic step: shade both successors of `i`, make it black. -/
def C1Coarse : CCmd :=
  ATOMIC (shade (A "left" (V "i")) ;; shade (A "right" (V "i")) ;; "col"⟦V "i"⟧ ::= .lit black)

/-- §6's C1.1 … C1.5. -/
def C1Fine : CCmd :=
  CMD ("m1" ::= A "left" (V "i")) ;;;
  ATOMIC (shade (V "m1")) ;;;
  CMD ("m2" ::= A "right" (V "i")) ;;;
  ATOMIC (shade (V "m2")) ;;;
  CMD ("col"⟦V "i"⟧ ::= .lit black)

/-- The appending phase: append white nodes (checking they are garbage),
    whiten black ones, fail on a grey one. -/
def appending : CCmd :=
  CMD ("i" ::= 0) ;;;
  CWHILE (V "i" <? M) (
    CMD ("c" ::= A "col" (V "i")) ;;;
    CIF (V "c" ==? .lit white) (ATOMIC appendChecked)
      (CMD (IF (V "c" ==? .lit black) ("col"⟦V "i"⟧ ::= .lit white) FAIL)) ;;;
    CMD ("i" ::= V "i" + 1))

/-- The collector, forever: marking, then appending. -/
def collector (C1 : CCmd) : CCmd :=
  CWHILE .tt (shadeRoots ;;; markingCycle C1 ;;; appending)

def collectorCoarse : CCmd := collector C1Coarse
def collectorFine : CCmd := collector C1Fine

/-! ## Programs and specification -/

/-- The locals of both threads. -/
def locals : List Var :=
  ["n", "s", "t", "pn", "ps", "u", "rj", "rr", "i", "k", "c", "m1", "m2"]

def arrays : List (GAVar × Expr) :=
  [("left", M), ("right", M), ("col", M), ("mreach", M), ("creach", M)]

/-- A mutator beside a collector. -/
def program (mutator collector : CCmd) : CProgram where
  ints := ["M", "R"]
  arrays := arrays
  procs := []
  locals := locals
  main := mutator ∥ collector

def gcCoarse : CProgram := program mutatorCoarse collectorCoarse
def gcFine : CProgram := program mutatorFine collectorFine

/-- `a[j]` in `σ` (`0` out of bounds). -/
def cell (σ : State) (a : GAVar) (j : Int) : Int := ((σ.arr a)[j.toNat]?).getD 0

/-- The entry states: `2 ≤ R ≤ M`, every edge to a node, no black node
    (the assumption of §4's proof of CC2), every colour white or grey. -/
def pre (σ : State) : Prop :=
  2 ≤ σ.gv "R" ∧ σ.gv "R" ≤ σ.gv "M" ∧
    ∀ j, 0 ≤ j → j < σ.gv "M" →
      (0 ≤ cell σ "left" j ∧ cell σ "left" j < σ.gv "M") ∧
      (0 ≤ cell σ "right" j ∧ cell σ "right" j < σ.gv "M") ∧
      (cell σ "col" j = white ∨ cell σ "col" j = grey)

/-- No run faults: the collector appends only garbage and meets no grey
    node while appending, and nothing reads or writes out of bounds. -/
def spec : CSpec := ⟨pre, fun _ _ => True⟩

end LHL.Conc.Programs.OnTheFlyGC
