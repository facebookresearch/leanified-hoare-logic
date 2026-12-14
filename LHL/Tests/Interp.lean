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
  Tests of the interpreters (`LHL/Interp.lean`).

  Every test runs a small program twice: the fast interpreter `frun`
  (`#guard`, compiled evaluation) and the reference interpreter `run`
  (kernel-checked with `decide`); `#guard` also checks that the two agree
  on the same initial state.  Coverage: every command, every fault kind,
  `ret`/`retv`/`lcall` (including `lcall` of a procedure without a value),
  recursion, short-circuit, bit-vectors, havoc oracles, blocked paths, fuel
  exhaustion, and the program-level entry points with a kernel-checked
  refutation of `Holds` and of `ProcHolds`.
-/
import LHL.Interp

namespace LHL.Tests.Interp

open LHL LHL.Interp

/-! ## Small syntax helpers (local to this file) -/

def L (s : String) : Expr := .lvar ⟨s⟩
def G (s : String) : Expr := .gvar ⟨s⟩
def A (a : String) (i : Expr) : Expr := .aread ⟨a⟩ i
instance : OfNat Expr k := ⟨.lit k⟩
instance : Add Expr := ⟨.intBinop .add⟩
instance : Sub Expr := ⟨.intBinop .sub⟩
instance : Mul Expr := ⟨.intBinop .mul⟩
instance : Div Expr := ⟨.intBinop .div⟩
instance : Mod Expr := ⟨.intBinop .mod⟩
instance : Neg Expr := ⟨.intUnop .neg⟩
def lt (a b : Expr) : BExpr := .intCmp .lt a b
def le (a b : Expr) : BExpr := .intCmp .le a b
def eq (a b : Expr) : BExpr := .intCmp .eq a b
def set (x : String) (e : Expr) : Cmd := .lassign ⟨x⟩ e
def gset (x : String) (e : Expr) : Cmd := .gassign ⟨x⟩ e
def seqs : List Cmd → Cmd
  | [] => .skip
  | [c] => c
  | c :: cs => .seq c (seqs cs)

/-! ## Observations -/

/-- What a test observes: the kind of end, and the values of some probe
    expressions in the final state (`-999` if a probe faults). -/
inductive Obs where
  | fault (k : Fault)
  /-- `none`: fell off the end; `some mv`: `ret`/`retv`. -/
  | exit (how : Option (Option Int)) (probes : List Int)
  | blocked
  | outOfFuel
  deriving DecidableEq, Repr

def probeVal (r : Except Fault Int) : Int :=
  match r with
  | .ok v => v
  | .error _ => -999

def obsRef (r : Res) (ps : List Expr) : Obs :=
  match r with
  | .done (.error k, _) => .fault k
  | .done (.ok (.ok σ), _) => .exit none (ps.map fun p => probeVal (evalExpr p σ))
  | .done (.ok (.ret mv σ), _) => .exit (some mv) (ps.map fun p => probeVal (evalExpr p σ))
  | .blocked => .blocked
  | .outOfFuel => .outOfFuel

def obsFast (r : MRes) (ps : List Expr) : Obs :=
  match r with
  | .done (.error k, _) => .fault k
  | .done (.ok (.ok m), _) => .exit none (ps.map fun p => probeVal (fevalExpr p m))
  | .done (.ok (.ret mv m), _) => .exit (some mv) (ps.map fun p => probeVal (fevalExpr p m))
  | .blocked => .blocked
  | .outOfFuel => .outOfFuel

/-! ## Procedures and initial states -/

/-- `fact(k)`: recursive, by `lcall` and `retv`. -/
def factP : Proc :=
  { params := [⟨"k"⟩], locals := [⟨"t"⟩],
    body := .ite (le (L "k") 1) (.retv 1)
      (.seq (.lcall ⟨"t"⟩ ⟨"fact"⟩ [L "k" - 1]) (.retv (L "k" * L "t"))) }

/-- `fib(k)`: doubly recursive. -/
def fibP : Proc :=
  { params := [⟨"k"⟩], locals := [⟨"u"⟩, ⟨"v"⟩],
    body := .ite (lt (L "k") 2) (.retv (L "k"))
      (seqs [.lcall ⟨"u"⟩ ⟨"fib"⟩ [L "k" - 1], .lcall ⟨"v"⟩ ⟨"fib"⟩ [L "k" - 2],
             .retv (L "u" + L "v")]) }

/-- `setA(i, v)`: a store into the global array `a`, through a call. -/
def setAP : Proc :=
  { params := [⟨"i"⟩, ⟨"v"⟩], locals := [], body := .store ⟨"a"⟩ (L "i") (L "v") }

/-- `noval(k)`: writes the global `g`, returns no value. -/
def novalP : Proc :=
  { params := [⟨"k"⟩], locals := [], body := gset "g" (L "k") }

/-- `early(k)`: leaves from inside a loop with `ret`. -/
def earlyP : Proc :=
  { params := [⟨"k"⟩], locals := [],
    body := .whileDo .tt (seqs [.ite (lt 3 (L "k")) .ret .skip, gset "g" (L "k"), set "k" (L "k" + 1)]) }

/-- `local(k)`: the callee's locals do not leak into the caller. -/
def localP : Proc :=
  { params := [⟨"x"⟩], locals := [], body := seqs [set "x" 100, .retv (L "x" + 1)] }

def procs : List (PName × Proc) :=
  [(⟨"fact"⟩, factP), (⟨"fib"⟩, fibP), (⟨"setA"⟩, setAP), (⟨"noval"⟩, novalP),
   (⟨"early"⟩, earlyP), (⟨"local"⟩, localP)]

def T : ProcTable := tableOf procs

/-- The fast initial state: `g = 7`, `a = [10, 20, 30, 40, 50]`. -/
def m0 : MState := ⟨MGlob.ofLists [(⟨"g"⟩, 7)] [(⟨"a"⟩, #[10, 20, 30, 40, 50])], ∅⟩

/-- The same state as a Core `State` the kernel can reduce. -/
def σ0 : State :=
  ⟨⟨fun g => if g.name = "g" then 7 else 0,
    fun a => if a.name = "a" then [10, 20, 30, 40, 50] else []⟩, fun _ => 0⟩

/-- Fast run, reference run from `m0.toState`, and their agreement. -/
def both (c : Cmd) (ps : List Expr) (hs : List Int := []) (fuel : Nat := 500) : Option Obs :=
  let f := obsFast (frun fuel T c m0 hs) ps
  let r := obsRef (run fuel T c m0.toState hs) ps
  if f = r then some f else none

def refObs (c : Cmd) (ps : List Expr) (hs : List Int := []) (fuel : Nat := 500) : Obs :=
  obsRef (run fuel T c σ0 hs) ps

/-! ## Commands -/

-- skip, assignments, sequencing
def tAssign : Cmd := seqs [.skip, set "x" 3, set "y" (L "x" * L "x" + G "g"), gset "g" (L "y" - 1)]
#guard both tAssign [L "x", L "y", G "g"] = some (.exit none [3, 16, 15])
example : refObs tAssign [L "x", L "y", G "g"] = .exit none [3, 16, 15] := by decide

-- store and array read
def tStore : Cmd := seqs [.store ⟨"a"⟩ 2 99, set "x" (A "a" 2 + A "a" 4)]
#guard both tStore [L "x", A "a" 2, A "a" 0] = some (.exit none [149, 99, 10])
example : refObs tStore [L "x", A "a" 2, A "a" 0] = .exit none [149, 99, 10] := by decide

-- havoc: oracle values, then 0 when the oracle is exhausted
def tHavoc : Cmd := seqs [.havocL ⟨"x"⟩, .havocG ⟨"g"⟩, .havocL ⟨"y"⟩]
#guard both tHavoc [L "x", G "g", L "y"] [42, -5] = some (.exit none [42, -5, 0])
example : refObs tHavoc [L "x", G "g", L "y"] [42, -5] = .exit none [42, -5, 0] := by decide
#guard both tHavoc [L "x", G "g", L "y"] = some (.exit none [0, 0, 0])

-- the unused oracle is returned
#guard (match run 10 T (.havocL ⟨"x"⟩) σ0 [1, 2, 3] with
  | .done (_, rest) => rest == [2, 3] | _ => false)

-- assert, assume
def tAssertOk : Cmd := seqs [set "x" 5, .assert (eq (L "x") 5)]
#guard both tAssertOk [L "x"] = some (.exit none [5])
example : refObs tAssertOk [L "x"] = .exit none [5] := by decide
def tAssertFail : Cmd := seqs [set "x" 5, .assert (eq (L "x") 6), set "x" 7]
#guard both tAssertFail [] = some (.fault .assertionFailed)
example : refObs tAssertFail [] = .fault .assertionFailed := by decide
def tAssumeOk : Cmd := seqs [.assume (eq (G "g") 7), set "x" 1]
#guard both tAssumeOk [L "x"] = some (.exit none [1])
def tAssumeFalse : Cmd := seqs [.assume (eq (G "g") 8), set "x" 1]
#guard both tAssumeFalse [] = some .blocked
example : refObs tAssumeFalse [] = .blocked := by decide
-- a fault in an assume's guard is a fault, not a blocked path
def tAssumeErr : Cmd := .assume (eq (A "a" 9) 0)
#guard both tAssumeErr [] = some (.fault .readOutOfBounds)

-- if / while
def tIte : Cmd := .ite (lt (G "g") 5) (set "x" 1) (set "x" 2)
#guard both tIte [L "x"] = some (.exit none [2])
def tWhile : Cmd :=
  seqs [set "i" 0, set "s" 0,
        .whileDo (lt (L "i") 5) (seqs [set "s" (L "s" + A "a" (L "i")), set "i" (L "i" + 1)])]
#guard both tWhile [L "i", L "s"] = some (.exit none [5, 150])
example : refObs tWhile [L "i", L "s"] = .exit none [5, 150] := by decide

-- ret / retv at the top level; `seq` and `while` propagate them
def tRet : Cmd := seqs [set "x" 1, .ret, set "x" 2]
#guard both tRet [L "x"] = some (.exit (some none) [1])
example : refObs tRet [L "x"] = .exit (some none) [1] := by decide
def tRetv : Cmd := seqs [set "x" 4, .whileDo .tt (.retv (L "x" * 10)), set "x" 2]
#guard both tRetv [L "x"] = some (.exit (some (some 40)) [4])
example : refObs tRetv [L "x"] = .exit (some (some 40)) [4] := by decide

/-! ## Calls -/

-- lcall and recursion
def tFact : Cmd := .lcall ⟨"r"⟩ ⟨"fact"⟩ [6]
#guard both tFact [L "r"] = some (.exit none [720])
example : refObs tFact [L "r"] = .exit none [720] := by decide
def tFib : Cmd := .lcall ⟨"r"⟩ ⟨"fib"⟩ [15]
#guard both tFib [L "r"] (fuel := 100) = some (.exit none [610])
example : refObs (.lcall ⟨"r"⟩ ⟨"fib"⟩ [7]) [L "r"] = .exit none [13] := by decide

-- call: the callee writes globals; the caller's locals are untouched
def tCall : Cmd := seqs [set "i" 3, .call ⟨"setA"⟩ [1, L "i" * 11], .call ⟨"early"⟩ [0]]
#guard both tCall [L "i", A "a" 1, G "g"] = some (.exit none [3, 33, 3])
example : refObs tCall [L "i", A "a" 1, G "g"] = .exit none [3, 33, 3] := by decide
def tLocal : Cmd := seqs [set "x" 5, .lcall ⟨"y"⟩ ⟨"local"⟩ [L "x"]]
#guard both tLocal [L "x", L "y"] = some (.exit none [5, 101])
example : refObs tLocal [L "x", L "y"] = .exit none [5, 101] := by decide

-- call discards a value; lcall of a procedure without a value faults
def tCallDrop : Cmd := .call ⟨"fact"⟩ [3]
#guard both tCallDrop [G "g"] = some (.exit none [7])
def tNoVal : Cmd := .lcall ⟨"r"⟩ ⟨"noval"⟩ [1]
#guard both tNoVal [] = some (.fault .noReturnValue)
example : refObs tNoVal [] = .fault .noReturnValue := by decide
def tNoValRet : Cmd := .lcall ⟨"r"⟩ ⟨"early"⟩ [0]
#guard both tNoValRet [] = some (.fault .noReturnValue)

-- arguments are evaluated left to right, the first fault wins
def tArgs : Cmd := .call ⟨"setA"⟩ [A "a" 7, 1 / 0]
#guard both tArgs [] = some (.fault .readOutOfBounds)
example : refObs tArgs [] = .fault .readOutOfBounds := by decide

-- a fault in the callee propagates
def tCalleeFault : Cmd := .call ⟨"setA"⟩ [5, 0]
#guard both tCalleeFault [] = some (.fault .writeOutOfBounds)
example : refObs tCalleeFault [] = .fault .writeOutOfBounds := by decide

-- an undefined procedure faults (after its arguments are evaluated)
def tUndef : Cmd := .call ⟨"nope"⟩ []
#guard both tUndef [] = some (.fault .undefinedProcedure)
example : refObs tUndef [] = .fault .undefinedProcedure := by decide
def tUndefL : Cmd := .lcall ⟨"x"⟩ ⟨"nope"⟩ [.intBinop .div 1 0]
#guard both tUndefL [] = some (.fault .divisionByZero)
example : refObs tUndefL [] = .fault .divisionByZero := by decide

/-! ## Faults -/

#guard both (set "x" (1 / 0)) [] = some (.fault .divisionByZero)
example : refObs (set "x" (1 / 0)) [] = .fault .divisionByZero := by decide
#guard both (set "x" (1 % 0)) [] = some (.fault .moduloByZero)
example : refObs (set "x" (1 % 0)) [] = .fault .moduloByZero := by decide
#guard both (set "x" (.bvBinop 32 .udiv 1 (.bvLit 32 (2 ^ 32)))) [] = some (.fault .divisionByZero)
#guard both (set "x" (.bvBinop 8 .srem 1 256)) [] = some (.fault .moduloByZero)
#guard both (set "x" (A "a" 5)) [] = some (.fault .readOutOfBounds)
example : refObs (set "x" (A "a" 5)) [] = .fault .readOutOfBounds := by decide
#guard both (set "x" (A "a" (-1))) [] = some (.fault .readOutOfBounds)
#guard both (set "x" (A "b" 0)) [] = some (.fault .readOutOfBounds)
#guard both (.store ⟨"a"⟩ 5 0) [] = some (.fault .writeOutOfBounds)
example : refObs (.store ⟨"a"⟩ 5 0) [] = .fault .writeOutOfBounds := by decide
#guard both (.store ⟨"a"⟩ (-1) 0) [] = some (.fault .writeOutOfBounds)
-- the index is evaluated before the value
#guard both (.store ⟨"a"⟩ (A "a" 9) (1 / 0)) [] = some (.fault .readOutOfBounds)
#guard both (.store ⟨"a"⟩ 9 (1 / 0)) [] = some (.fault .divisionByZero)
-- faults in guards
#guard both (.ite (eq (1 / 0) 0) .skip .skip) [] = some (.fault .divisionByZero)
#guard both (.whileDo (eq (1 % 0) 0) .skip) [] = some (.fault .moduloByZero)
#guard both (.retv (A "a" 5)) [] = some (.fault .readOutOfBounds)

/-! ## Short-circuit -/

def tAnd : Cmd := seqs [set "i" 7, .ite (.and (lt (L "i") 5) (eq (A "a" (L "i")) 0)) (set "x" 1) (set "x" 2)]
#guard both tAnd [L "x"] = some (.exit none [2])
example : refObs tAnd [L "x"] = .exit none [2] := by decide
def tOr : Cmd := seqs [set "i" 7, .assert (.or (le 5 (L "i")) (eq (A "a" (L "i")) 0))]
#guard both tOr [L "i"] = some (.exit none [7])
def tNot : Cmd := .assert (.not (.or .ff (eq (A "a" 7) 0)))
#guard both tNot [] = some (.fault .readOutOfBounds)

/-! ## Integer and bit-vector operators -/

-- Euclidean division
#guard both (seqs [set "q" ((-7) / 2), set "r" ((-7) % 2), set "n" (-(L "q"))]) [L "q", L "r", L "n"]
  = some (.exit none [-4, 1, 4])
example : refObs (seqs [set "q" ((-7) / 2), set "r" ((-7) % 2)]) [L "q", L "r"]
  = .exit none [-4, 1] := by decide

def bv (w : Nat) (op : BvBinOp) (a b : Expr) : Expr := .bvBinop w op a b
def tBv : Cmd := seqs [
  set "a" (bv 32 .add (.bvLit 32 0xFFFFFFFF) (.bvLit 32 1)),      -- wraps to 0
  set "b" (bv 8 .sdiv (.bvLit 8 128) (.bvLit 8 255)),             -- -128 / -1 wraps: 128
  set "c" (.bvSCast 8 200),                                        -- -56
  set "d" (bv 32 .shl 1 40),                                       -- shift ≥ width: 0
  set "e" (bv 8 .ashr (.bvLit 8 0x80) 9),                          -- sign fill: 255
  set "f" (.bvUnop 16 .not 0),                                     -- 65535
  set "h" (.bvUnop 8 .neg 1),                                      -- 255
  set "s" (bv 8 .srem (.bvLit 8 249) 4),                           -- -7 rem 4 = -3: 253
  set "u" (.bvCast 8 (-1)),                                        -- 255
  .ite (.bvCmp 8 .slt 200 1) (set "t" 1) (set "t" 0),              -- -56 < 1
  .ite (.bvCmp 8 .ult 200 1) (set "v" 1) (set "v" 0)]              -- 200 < 1 is false
def tBvProbes : List Expr := [L "a", L "b", L "c", L "d", L "e", L "f", L "h", L "s", L "u", L "t", L "v"]
#guard both tBv tBvProbes = some (.exit none [0, 128, -56, 0, 255, 65535, 255, 253, 255, 1, 0])
example : refObs tBv tBvProbes = .exit none [0, 128, -56, 0, 255, 65535, 255, 253, 255, 1, 0] := by
  decide

/-! ## Fuel -/

def tLoop : Cmd := .whileDo .tt .skip
#guard both tLoop [] (fuel := 50) = some .outOfFuel
example : refObs tLoop [] (fuel := 50) = .outOfFuel := by decide
-- the fuel bounds loop iterations, not just nesting
#guard both tWhile [L "s"] (fuel := 5) = some .outOfFuel

/-! ## Programs: entry states, `Program.exec`, refutations -/

/-- `n` and an array `a` of size `n`; `main` asserts every element is
    nonzero. -/
def progAll : Program where
  ints := [⟨"n"⟩]
  arrays := [(⟨"a"⟩, G "n")]
  procs := [(⟨"main"⟩,
    { params := [], locals := [⟨"i"⟩],
      body := seqs [set "i" 0,
        .whileDo (lt (L "i") (G "n")) (seqs [.assert (.not (eq (A "a" (L "i")) 0)), set "i" (L "i" + 1)])] })]
  main := ⟨"main"⟩

example : progAll.sizesArrayFree = true := by decide

-- arrays are truncated or zero-padded to their declared size
#guard (match progAll.exec 1000 [(⟨"n"⟩, 3)] [(⟨"a"⟩, #[1, 2, 3, 4])] with
  | .done (.ok e, _) => (e.state.arr ⟨"a"⟩).toList == [1, 2, 3] | _ => false)
#guard (match progAll.exec 1000 [(⟨"n"⟩, 3)] [(⟨"a"⟩, #[1, 2])] with
  | .done (.error .assertionFailed, _) => true | _ => false)
#guard (match progAll.exec 1000 [(⟨"n"⟩, -2)] [] with
  | .done (.ok e, _) => (e.state.arr ⟨"a"⟩).size == 0 | _ => false)

def specAll : Spec := ⟨fun _ => True, fun _ _ => True⟩

/-- A kernel-checked refutation through the reference interpreter. -/
def σAll : State :=
  ⟨⟨fun g => if g.name = "n" then 2 else 0, fun a => if a.name = "a" then [1, 0] else []⟩,
   fun _ => 0⟩

theorem σAll_entry : IsEntryState progAll σAll := by
  refine ⟨_, _, rfl, fun ga => ?_⟩
  by_cases h : ga.name = "a"
  · have : ga = ⟨"a"⟩ := by cases ga; simp_all
    subst this; decide
  · have : (⟨"a"⟩ : GAVar) ≠ ga := by intro h'; subst h'; exact h rfl
    simp [h, progAll, findSize, this]

example : ¬ Holds specAll progAll :=
  not_holds_of_run_error (n := 100) (hs := []) (hs' := []) (k := .assertionFailed) rfl σAll_entry
    trivial rfl

/-- The same with a postcondition: `main` must end with `i = 0`. -/
def progSum : Program where
  ints := [⟨"s"⟩]
  arrays := []
  procs := [(⟨"main"⟩,
    { params := [], locals := [⟨"i"⟩],
      body := seqs [set "i" 0,
        .whileDo (lt (L "i") 3) (seqs [gset "s" (G "s" + L "i"), set "i" (L "i" + 1)])] })]
  main := ⟨"main"⟩

def specSum : Spec := ⟨fun σ => σ.glob.vars ⟨"s"⟩ = 0, fun _ e => e.state.loc ⟨"i"⟩ = 0⟩

def σSum : State := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩

example : ¬ Holds specSum progSum :=
  not_holds_of_runRefutes (n := 100) (hs := []) (σ₀ := σSum)
    (bad := fun e => decide (e.state.loc ⟨"i"⟩ ≠ 0))
    rfl ⟨_, _, rfl, fun _ => rfl⟩ rfl
    (fun e hb hpost => by simp only [specSum] at hpost; simp [hpost] at hb)
    (by decide)

/-- `ProcHolds` refutation: `fact` is claimed to return its argument;
    `fact(3) = 6`. -/
def specFact : Contract := Contract.returning (fun _ => True) (fun i r _ => r = i.2.headD 0)

example : ¬ ProcHolds specFact T ⟨"fact"⟩ :=
  not_procHolds_of_runRefutes (n := 50) (hs := []) (γ := ⟨fun _ => 0, fun _ => []⟩) (vs := [3])
    (bad := fun e => decide (e.retVal ≠ some 3)) rfl rfl trivial
    (fun e hb hpost => by
      match e with
      | .ok _ => exact hpost
      | .ret none _ => exact hpost
      | .ret (some v) _ =>
        simp only [specFact, Contract.returning, List.headD] at hpost
        subst hpost; simp [Exit.retVal] at hb)
    (by decide)

-- the fast `execProc` on the same call
#guard (match execProc procs ⟨"fact"⟩ (MGlob.ofLists [] []) [3] 100 with
  | .done (.ok (.ret (some v) _), _) => v == 6 | _ => false)
#guard (match execProc procs ⟨"fact"⟩ (MGlob.ofLists [] []) [3, 4] 100 with
  | .blocked => true | _ => false)

end LHL.Tests.Interp
