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
  Dijkstra, Lamport, Martin, Scholten and Steffens, "On-the-fly garbage
  collection: an exercise in cooperation" (CACM 21(11), 1978): the
  programs and their specification (`gcCoarse`, `gcFine` and what they
  use are defined in `LHLConc/Bench/OnTheFlyGC.lean`, the benchmark
  vocabulary; the unsafe variants and the well-formedness theorems here);
  the rely-guarantee proofs are in `OnTheFlyGC/` (`OnTheFlyGC.md`).  Ported from
  Leanified's `Conc/Examples/Classics/OnTheFlyGC/Common.lean`; read its
  `README.md` for the model.  Only the syntax changes: global scalars
  are `G "M"`, `G "R"`, locals `V "…"`, every scalar other than `M` and
  `R` is local to its thread.

  ## The memory

  `M` nodes `0 … M-1`, each with a left and a right successor (arrays
  `left`, `right`) and a colour (`col`: 0 white, 1 grey, 2 black).  The
  roots are `0 … R-1`: `NIL = 0`, whose edges stand for missing ones, and
  `FREE = 1`, from whose left edge the free list hangs.  `M` and `R` are
  inputs, written by nobody.

  ## Reachability in the program

  The mutator may only redirect an edge of a reachable node towards a
  reachable node, and the property checked is that the collector appends
  only garbage (CC2).  Both compute reachability inside an atomic block
  with `reachCode`, a sequential loop nest, each thread marking into its
  own scratch array (`mreach`, `creach`).  No procedure is involved:
  `reachCode` is inline code, so `procs = []`.

  ## The programs

  The coarse-grained solution of §5 (`mutatorCoarse`, `collectorCoarse`)
  and the fine-grained one of §6 (`mutatorFine`, `collectorFine`), the
  paper's atomic operations as atomic blocks, everything else one
  statement per step.  The mutator chooses its edge and target by
  `havoc`; a choice the paper's mutator could not make is a step that
  does nothing.  The collector `fail`s (`assert false`) if it appends a
  reachable node or meets a grey node while appending.  Two unsafe
  variants: `mutatorSW` (Stenning and Woodger's finer split of M1) and
  `mutatorNoShade`.

  ## The specification

  Safety: no interleaving faults (postcondition `True`).  CC1 and the
  termination of the marking phase are progress properties, out of
  scope.
-/
import LHLConc.Bench.OnTheFlyGC
import LHLConc.WfCheck

namespace LHL.Conc.Programs.OnTheFlyGC

open LHL LHL.Conc

/-! ## Two unsafe variants -/

/-- §4's finer split of M1, unsafe: shade the future target, then (if the
    choice is still allowed) redirect towards it. -/
def mutatorSW : CCmd :=
  CWHILE .tt (CMD choose ;;;
    ATOMIC (reachCode "mreach" ;; WHEN chosenOk (shade (V "t"))) ;;;
    ATOMIC redirectIfOk)

/-- A mutator that never shades, unsafe. -/
def mutatorNoShade : CCmd := CWHILE .tt (CMD choose ;;; ATOMIC redirectIfOk)

def gcSW : CProgram := program mutatorSW collectorCoarse
def gcNoShade : CProgram := program mutatorNoShade collectorCoarse

theorem gcCoarse_wf : WfCProgram gcCoarse := by decide
theorem gcFine_wf : WfCProgram gcFine := by decide
theorem gcSW_wf : WfCProgram gcSW := by decide
theorem gcNoShade_wf : WfCProgram gcNoShade := by decide

end LHL.Conc.Programs.OnTheFlyGC
