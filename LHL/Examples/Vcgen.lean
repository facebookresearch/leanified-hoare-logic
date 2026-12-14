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
  Example proofs in the vcgen method (`LHL/Vcgen/VcgenHelpers.lean`,
  `docs/arms/vcgen.md`): example programs of `LHL/Examples/Programs.lean`,
  proved through the verification-condition generator (untrusted).  The
  proofs import only the arm's scope and the programs, and their own
  terms reach no `BigStep`, `Safe` or `ExactContracts`
  (`LHL/Tests/VcgenScope.lean`); the `Holds` and `ProcHolds` corollaries,
  through the metatheory, are `LHL/Examples/VcgenHolds.lean`.  The arithmetic helper
  lemmas below are copied from `LHL/Examples/Proofs.lean`.

  | Program | Shows |
  |---|---|
  | `factProg` | a recursive procedure with a contract, `lcall`, `retv` |
  | `arrayMax` | a loop over an input array, invariant on the entry state |
  | `bytesProg` | array stores and bit-vector code, two contracts |
  | `clampProg` | the program's `Spec` from `main`'s contract (`ProgramVC`, `of_programVC`) |
  | `bvProg` | bit-vector operators and comparisons, unfolded by `vc_gen` |
  | `chain 10` | ten conditionals in sequence: joins, and cuts for linear goals |
-/

import LHL.Vcgen.VcgenHelpers
import LHL.Examples.Programs

namespace LHL.Vcgen.Examples

open LHL LHL.Vcgen LHL.Examples

/-! ## Recursion: `fact` -/

def factAnn : Annots := [("fact", { spec := factSpec })]

theorem factorial_pred_mul (x : Int) (h : 0 < x) : x * factorial (x.toNat - 1) = factorial x.toNat := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, x = (m + 1 : Nat) := ⟨x.toNat - 1, by omega⟩
  simp [factorial]

theorem fact_vc : ProcsVC factProg factAnn := by
  vc_gen [factProg, factProc, factAnn, factSpec, Contract.returning]
  vc_split
  case fact.ret1 =>
    obtain rfl : x = 0 := by omega
    exact ⟨0, rfl, rfl⟩
  case fact.ret2 => exact ⟨x, rfl, by rw [callpost1.1, factorial_pred_mul x cond1], callpost1.2⟩


theorem factMain_vc : MainVC factProg factAnn factMainSpec [] := by
  vc_gen [factProg, factProc, factAnn, factSpec, Contract.returning, factMainSpec]
  vc_split
  case post => exact callpost1.1

/-- The program, in the method. -/
theorem factProg_provable : ProgramProvable factMainSpec factProg := ⟨_, _, _, fact_vc, factMain_vc⟩

/-! ## A loop over an array: `arrayMax` -/

/-- The globals need not be restated: the generator conjoins the loop's
    frame, every slot the loop body does not write keeping its value from
    the loop's entry (here `wframe1_glob : σw1.glob = σ₀.glob`). -/
def maxInv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  (∀ k : Nat, (k : Int) < σ.loc "i" → a[k]?.getD 0 ≤ σ.loc "m") ∧ σ.loc "m" ∈ a

theorem arrayMax_vc : MainVC arrayMax [] arrayMaxSpec [maxInv] := by
  vc_gen [arrayMax, arrayMaxBody, arrayMaxSpec, maxInv]
  vc_intros
  -- `hlen_a : (σ₀.glob.arrs "a").length = (σ₀.glob.vars "n").toNat`
  vc_entry
  -- `omega` and `grind` close all but the exit's `∀ v ∈ a, v ≤ m`
  vc_arith
  case post =>
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have := inv1_3 k (by omega)
    rwa [List.getElem?_eq_getElem hk, Option.getD_some] at this

/-- The same, by hand, without `grind`. -/
theorem arrayMax_vc' : MainVC arrayMax [] arrayMaxSpec [maxInv] := by
  vc_gen [arrayMax, arrayMaxBody, arrayMaxSpec, maxInv]
  vc_intros
  vc_entry
  all_goals try omega
  case while1.entry =>
    obtain rfl : k = 0 := by omega
    exact Int.le_refl _
  case while1.entry => exact LHL.Lib.getD_mem (by omega)
  case while1.inductive.if1_then =>
    -- the join's first case: `m` took the value `a[i]` (`cond1`)
    by_cases hk : (k : Int) < σw1.loc "i"
    · exact Int.le_of_lt (Int.lt_of_le_of_lt (inv1_3 k hk) cond1)
    · obtain rfl : k = (σw1.loc "i").toNat := by omega
      exact Int.le_refl _
  case while1.inductive.if1_then => exact LHL.Lib.getD_mem (by omega)
  case while1.inductive.if1_else =>
    -- the second case: `m` kept its value, `a[i] ≤ m` (`cond1`)
    by_cases hk : (k : Int) < σw1.loc "i"
    · exact inv1_3 k hk
    · obtain rfl : k = (σw1.loc "i").toNat := by omega
      exact cond1
  case post =>
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have := inv1_3 k (by omega)
    rwa [List.getElem?_eq_getElem hk, Option.getD_some] at this

/-- The program, in the method. -/
theorem arrayMax_provable : ProgramProvable arrayMaxSpec arrayMax := .of_main arrayMax_vc

/-! ## Array stores and bit-vectors: `bytesProg` -/

/-- The four cells `write32` sets read back as its bytes. -/
theorem write32Mem_get (mem : List Int) (p v : Int) (hp : 0 ≤ p)
    (hlen : p + 4 ≤ mem.length) (k : Nat) (hk : k < 4) :
    (write32Mem mem p v)[(p + k).toNat]? = some (byteOf v k) := by
  have h1 : (p + 1).toNat = p.toNat + 1 := by omega
  have h2 : (p + 2).toNat = p.toNat + 2 := by omega
  have h3 : (p + 3).toNat = p.toNat + 3 := by omega
  have hk' : (p + k).toNat = p.toNat + k := by omega
  have hl : p.toNat + 3 < mem.length := by omega
  rw [hk']
  simp only [write32Mem, h1, h2, h3]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp [List.getElem?_set, hl] <;> omega

/-- The value `read32` computes from four cells: `b0 | b1 << 8 | b2 << 16
    | b3 << 24` on 32 bits, as the generator states it (bit-vector values
    as `Int` formulas, `LHL/Lib/Data.lean`). -/
def read32Of (b0 b1 b2 b3 : Int) : Int :=
  (((((b0 % 4294967296).toNat ||| (b1 * 256 % 4294967296).toNat : Nat) : Int) %
      4294967296).toNat |||
    ((((b2 * 65536 % 4294967296).toNat ||| (b3 * 16777216 % 4294967296).toNat : Nat) : Int) %
      4294967296).toNat : Nat)

/-- The contract of `read32`: four cells in bounds; the result is
    `read32Of` of them; no global changes. -/
def read32Spec : Contract :=
  .returning (fun (γ, args) => ∃ p, args = [p] ∧ 0 ≤ p ∧ p + 4 ≤ (γ.arr "mem").length)
    (fun (γ, args) v γ' => ∃ p, args = [p] ∧ γ' = γ ∧
      let m := γ.arr "mem"
      v = read32Of (m[p.toNat]?.getD 0) (m[(p + 1).toNat]?.getD 0) (m[(p + 2).toNat]?.getD 0)
        (m[(p + 3).toNat]?.getD 0))

def bytesAnn : Annots := [("write32", { spec := write32Spec }), ("read32", { spec := read32Spec })]

theorem bytes_procs_vc : ProcsVC bytesProg bytesAnn := by
  vc_gen [bytesProg, write32, read32, bytesAnn, write32Spec, read32Spec, Contract.returning,
    Contract.void]
  vc_split
  all_goals try omega
  case write32.post =>
    refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
    have h32 : x_1 % 4294967296 = x_1 := Int.emod_eq_of_lt hpre_2 hpre_3
    simp only [LHL.Lib.upd_upd_same, write32Mem, byteOf, h32]
    simp
  case read32.ret1 => exact ⟨x, rfl, rfl⟩

theorem bytes_main_vc : MainVC bytesProg bytesAnn bytesSpec [] := by
  vc_gen [bytesProg, write32, read32, bytesAnn, write32Spec, read32Spec, Contract.returning,
    Contract.void, bytesSpec]
  vc_intros
  vc_entry
  case call1.pre => exact ⟨_, _, ⟨rfl, rfl⟩, hpre, by omega, by decide, by decide⟩
  case call2.pre => rw [callpost1_3]; exact hpre
  case call2.pre => rw [callpost1_3]; simp [upd, write32Mem]; omega
  case assert1 =>
    rw [callpost1_3]
    simp only [upd, ite_true]
    generalize σ₀.glob.arrs "mem" = M at *
    generalize σ₀.glob.vars "buf" = p at *
    have r := write32Mem_get M p 305419896 hpre (by omega)
    have r0 : (write32Mem M p 305419896)[p.toNat]? = some (byteOf 305419896 0) := by
      simpa using r 0 (by decide)
    have r1 : (write32Mem M p 305419896)[(p + 1).toNat]? = some (byteOf 305419896 1) := by
      simpa using r 1 (by decide)
    have r2 : (write32Mem M p 305419896)[(p + 2).toNat]? = some (byteOf 305419896 2) := by
      simpa using r 2 (by decide)
    have r3 : (write32Mem M p 305419896)[(p + 3).toNat]? = some (byteOf 305419896 3) := by
      simpa using r 3 (by decide)
    rw [r0, r1, r2, r3]
    decide

/-- The program, in the method. -/
theorem bytesProg_provable : ProgramProvable bytesSpec bytesProg :=
  ⟨_, _, _, bytes_procs_vc, bytes_main_vc⟩

/-! ## Through `main`'s contract: `clampProg` -/

/-- `main` gets a contract too; `ProgramVC` derives the program's
    `Spec` from it. -/
def clampAnn : Annots := [("clamp", { spec := clampSpec }),
  ("main", { spec := ⟨fun _ => True, fun _ e => 0 ≤ e.state.gv "out" ∧ e.state.gv "out" ≤ 255⟩ })]

theorem clamp_program_vc : ProgramVC clampProg clampAnn clampMainSpec := by
  vc_gen [clampProg, clampProc, clampAnn, clampSpec, Contract.returning, clampMainSpec]
  vc_split
  all_goals first | omega | (refine ⟨_, _, _, ⟨rfl, rfl, rfl⟩, ?_⟩; omega)

/-- The program, in the method: `ProgramVC` is a proof
    (`ProgramProvable.of_programVC`: `main`'s body checked against its
    own contract, with its annotation's invariants and cuts). -/
theorem clampProg_provable : ProgramProvable clampMainSpec clampProg :=
  .of_programVC clamp_program_vc

/-! ## Bit-vector operators and tests: `bvProg`

`vc_gen` states every operator's value as an `Int` formula
(`LHL/Lib/Data.lean`): `~~~x` on 8 bits is `255 - x % 256`, `-x` is
`-x % 256`, and `x <u y` is `x % 256 < y % 256` (the test `t <u t` is
false, so its branch has no condition left). -/

/-- `t := ~~~g`, `u := -g` (8 bits), and both undo themselves. -/
def bvBody : Cmd := block [
  "t" ::= BV.compl 8 (G "g"),
  "u" ::= BV.neg 8 (G "g"),
  ASSERT (BV.eq 8 (BV.compl 8 (V "t")) (G "g")),
  ASSERT (BV.eq 8 (BV.neg 8 (V "u")) (G "g")),
  IF (BV.ult 8 (V "t") (V "t")) (ASSERT .ff) SKIP]

def bvProg : Program where
  ints := ["g"]
  arrays := []
  procs := [("main", proc [] ["t", "u"] bvBody)]
  main := "main"

theorem bvProg_vc : MainVC bvProg [] safetySpec [] := by
  vc_gen [bvProg, bvBody, block, safetySpec]
  vc_split
  -- `~~~(~~~g)` and `-(-g)` on 8 bits: `Int` formulas modulo `256`
  case assert1 => omega
  case assert2 => omega

theorem bvProg_provable : ProgramProvable safetySpec bvProg := .of_main bvProg_vc

/-! ## Ten conditionals in sequence: `chain 10`

`vcj` states the rest of the body once after each conditional (VC size
linear in `n`; `LHL/Tests/VcSize.lean` measures it), but taking every
join apart (`vc_intros`) still gives `2^n` paths.  A cut at each
conditional (`x ∈ [0, 2k]` after the `k`-th) gives a linear number of
goals (36 for `n = 10`), closed by `omega`. -/

/-- `n` conditionals, each adding 1 or 2 to `x`. -/
def chainIfs : Nat → List Cmd
  | 0 => []
  | n + 1 => IF (G "g" >? V "x") ("x" ::= V "x" + 1) ("x" ::= V "x" + 2) :: chainIfs n

/-- `x := 0`, `n` conditionals, then `assert x ≤ 2n`. -/
def chainBody (n : Nat) : Cmd :=
  block ((("x" : Var) ::= 0) :: chainIfs n ++ [ASSERT (V "x" <=? .lit (2 * n))])

def chain (n : Nat) : Program where
  ints := ["g"]
  arrays := []
  procs := [("main", proc [] ["x"] (chainBody n))]
  main := "main"

/-- The cuts of conditionals `k + 1, …, k + n`: `0 ≤ x ≤ 2j` after the
    `j`-th. -/
def chainCuts (k : Nat) : Nat → List (Option Inv)
  | 0 => []
  | n + 1 => some (fun _ σ => 0 ≤ σ.loc "x" ∧ σ.loc "x" ≤ 2 * ((k + 1 : Nat) : Int)) ::
      chainCuts (k + 1) n

theorem chain10_vc : MainVC (chain 10) [] safetySpec [] (chainCuts 0 10) := by
  vc_gen [chain, chainBody, chainIfs, chainCuts, block, safetySpec]
  vc_intros
  all_goals omega

theorem chain10_provable : ProgramProvable safetySpec (chain 10) := .of_main chain10_vc

end LHL.Vcgen.Examples
