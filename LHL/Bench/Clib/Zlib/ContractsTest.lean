/-
  SPDX-License-Identifier: Apache-2.0

  Sanity checks of the zlib contracts' frame vocabulary (not imported by
  any task): `deflate`'s and `deflate_slow`'s frames over the global
  state, the `compress2` input refill the `deflate` contract describes,
  and `toContractFrame` on a contract that reads a caller's local.
-/
import LHL.Bench.Clib.Zlib.Contracts

namespace LHL.Bench.Clib.Zlib.ContractsTest

open LHL LHL.Bench.Clib LHL.Bench.Clib.Zlib

/-- Every scalar `7`, `mem` holding `[0, 0, 5, 0]`. -/
def γ0 : Globals := { vars := fun _ => 7, arrs := fun a => if a = "mem" then [0, 0, 5, 0] else [] }

/-- `deflate(strm = 100, flush = 4)` enters with its parameters set and its
locals zero; a caller's local (`source_len`) and the memory are untouched. -/
example : (Deflate.deflate.enter γ0 [100, 4]).vars "strm" = 100 := by decide
example : (Deflate.deflate.enter γ0 [100, 4]).vars "flush" = 4 := by decide
example : (Deflate.deflate.enter γ0 [100, 4]).vars "checked" = 0 := by decide
example : (Deflate.deflate.enter γ0 [100, 4]).vars "source_len" = 7 := by decide
example : (Deflate.deflate.enter γ0 [100, 4]).arrs "mem" = [0, 0, 5, 0] := by decide

/-- Leaving `deflate_slow` gives its frame back the caller's values and
keeps the callee's other scalars and arrays. -/
example : (DeflateSlow.deflateSlow.exit γ0 (DeflateSlow.deflateSlow.enter γ0 [1, 2])).vars "running" = 7 := by
  decide
example : (DeflateSlow.deflateSlow.exit γ0 ((γ0.setVar "heap_top" 9).setVar "running" 1)).vars "heap_top" = 9 := by
  decide

/-- `compress2`'s input refill: an empty `avail_in` (cell `strm + 1`) gets
the remaining `source_len`, which drops to `0`. -/
example : IntermediateSpecs.PutByte.cell (IntermediateSpecs.Deflate.refillInput (γ0.setVar "source_len" 3) 0) 1 = 3 := by decide
example : (IntermediateSpecs.Deflate.refillInput (γ0.setVar "source_len" 3) 0).vars "source_len" = 0 := by decide
/-- A non-empty `avail_in` (cell `strm + 1` of `strm = 1`, holding 5) is left alone. -/
example : (IntermediateSpecs.Deflate.refillInput (γ0.setVar "source_len" 3) 1).vars "source_len" = 3 := by decide

/-- A contract that reads a caller's local `n`: through `toContract` it
speaks of a global `n` (here `7`), through `toContractFrame` of every
value of `n`, the same after the call. -/
def readsLocal : ReturnSpec where
  pre := fun _ γ => γ.vars "n" = 5
  post := fun _ γ r γ' => r = γ.vars "n" ∧ γ'.vars "n" = 5

example : ¬ (ReturnSpec.toContract readsLocal).pre (γ0, []) := by
  simp [ReturnSpec.toContract, Contract.returning, readsLocal, γ0]
example : (ReturnSpec.toContractFrame readsLocal ["n"]).pre (γ0, []) :=
  ⟨[5], rfl⟩

end LHL.Bench.Clib.Zlib.ContractsTest
