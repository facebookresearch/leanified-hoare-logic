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
  Parallel quicksort, recursive: facts about the program and its
  specification, which are defined in `LHLConc/Bench/ParallelQuickSort.lean`
  (the benchmark vocabulary: definitions only); no proof here.  Ported from Leanified's
  `Conc/Examples/Classics/ParallelQuickSort/ParallelQuickSort.lean`.
  The standard algorithm (quicksort with Lomuto's partition, as in
  Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*,
  ch. 7), parallel at the top level:

      int n;  int a[n];               -- contents arbitrary: the entry state's

      partition(lo, hi):              -- Lomuto, pivot a[hi]; returns its final place
        piv := a[hi];  i := lo - 1;  j := lo;
        while j < hi do {
          v := a[j];
          if v <= piv then { i := i + 1;  t := a[i];  a[i] := v;  a[j] := t };
          j := j + 1
        };
        t := a[i + 1];  a[i + 1] := piv;  a[hi] := t;
        return i + 1

      quicksort(lo, hi):              -- sequential, recursive
        if lo < hi then { p := partition(lo, hi);  quicksort(lo, p - 1);  quicksort(p + 1, hi) }

      main:
        if 0 < n - 1 then {
          p := partition(0, n - 1);
          quicksort(0, p - 1)  ∥  quicksort(p + 1, n - 1)
        }

  ## Shape

  - **Two procedures**, `partition` returning the pivot's place by
    `return` (the release's calls return values; Leanified's version left
    it in a thread-local global `r`), and the recursive `quicksort`.  Of
    the two shapes available (this one, or the release's sequential
    `quickSortRec`, with the partition inlined in the one recursive
    procedure), this one is chosen for the proof: `partition`'s contract
    (it permutes `a[lo..hi]`, touches nothing else, returns `p ∈ [lo, hi]`
    with the order facts around `a[p]`) is proved once and used three
    times (by `main` before the fork, and by `quicksort`), and
    `quicksort`'s body is three calls under a guard, so the recursive
    contract has a short body to be proved against.
  - **Parallel at the top level only.**  A procedure body is a sequential
    `Cmd`, which has no `∥`; `main` is the first round of the sort, its
    two sub-ranges sorted in parallel, each by sequential recursion.
    Each thread's calls run statement by statement under its own frames
    (`LHLConc/Semantics.lean`), so both threads run `quicksort` and
    `partition` at once.
  - **One shared access per statement**, as in Leanified: an element is
    read into a local (`v`, `t`, `piv`) before it is compared or stored;
    a swap is a read and two writes.  The shared state is `n` (written by
    nobody) and the cells of `a`.  Both threads start with a copy of
    `main`'s locals (`p`).

  ## Specification

  From an array of `n ≥ 0` cells, no interleaving faults (no access out
  of bounds) and every interleaving that ends leaves `a` sorted and a
  permutation of the entry array: the release's `quickSortRec`
  postcondition (`post_iff_quickSortRec`).

  ## Why the threads do not interfere

  `partition(lo, hi)` with `lo ≤ hi` reads and writes only cells in
  `[lo, hi]` and returns a place in `[lo, hi]`; so `quicksort(lo, hi)`
  touches only `[lo, hi]`, by induction on the recursion.  After `main`'s
  partition the left thread touches only `[0, p)`, the right one only
  `(p, n)`; neither touches `a[p]` nor writes `n`.  So every interleaving
  does what the left thread then the right one does.
-/
import LHLConc.Bench.ParallelQuickSort
import LHLConc.WfCheck

namespace LHL.Conc.Programs.ParallelQuickSort

open LHL LHL.Conc

/-- The notation parses as intended: the fork is the second half of the
    guarded sequence. -/
theorem main_shape :
    main = .ite (0 <? G "n" - 1)
      (.seq (.basic (.lcall "p" "partition" [0, G "n" - 1])) (.par left right)) (.basic .skip) :=
  rfl

/-- The sequential `quickSortRec`'s specification, read on the final
    state. -/
theorem post_iff_quickSortRec (σ₀ σ : State) :
    spec.post σ₀ σ ↔ Bench.Textbook.QuickSortRec.spec.post σ₀ (.ok σ) := Iff.rfl

theorem pre_eq_quickSortRec : spec.pre = Bench.Textbook.QuickSortRec.spec.pre := rfl

theorem program_wf : WfCProgram program := by decide

end LHL.Conc.Programs.ParallelQuickSort
