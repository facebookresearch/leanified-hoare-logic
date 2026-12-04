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
  Parallel quicksort, recursive: the program and its specification.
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

  A procedure body is a sequential `Cmd`; each thread's calls run
  statement by statement under its own frames (`LHLConc/Semantics.lean`),
  so both threads run `quicksort` and `partition` at once.  An element is
  read into a local (`v`, `t`, `piv`) before it is compared or stored.
  Both threads start with a copy of `main`'s locals (`p`).

  Specification: from an array of `n ≥ 0` cells, no interleaving faults
  (no access out of bounds) and every interleaving that ends leaves `a`
  sorted and a permutation of the entry array.

  Benchmark vocabulary: definitions only, no theorem.
-/
import LHLConc.Notation
import LHL.Bench.Textbook.QuickSortRec

namespace LHL.Conc.Programs.ParallelQuickSort

open LHL LHL.Conc

/-- Lomuto's loop over `[lo, hi)`, the pivot in `piv`. -/
def partitionLoop : Cmd :=
  WHILE (V "j" <? V "hi") (
    "v" ::= A "a" (V "j") ;;
    WHEN (V "v" <=? V "piv") (
      "i" ::= V "i" + 1 ;;
      "t" ::= A "a" (V "i") ;;
      "a"⟦V "i"⟧ ::= V "v" ;;
      "a"⟦V "j"⟧ ::= V "t") ;;
    "j" ::= V "j" + 1)

/-- Lomuto's partition of `a[lo..hi]` around `a[hi]`; returns the
    pivot's final place. -/
def partitionBody : Cmd :=
  "piv" ::= A "a" (V "hi") ;;
  "i" ::= V "lo" - 1 ;;
  "j" ::= V "lo" ;;
  partitionLoop ;;
  "t" ::= A "a" (V "i" + 1) ;;
  "a"⟦V "i" + 1⟧ ::= V "piv" ;;
  "a"⟦V "hi"⟧ ::= V "t" ;;
  RETURN (V "i" + 1)

/-- `if lo < hi then { p := partition(lo, hi); quicksort(lo, p - 1);
    quicksort(p + 1, hi) }`. -/
def quicksortBody : Cmd :=
  WHEN (V "lo" <? V "hi") (
    "p" ::= CALL "partition" [V "lo", V "hi"] ;;
    CALL "quicksort" [V "lo", V "p" - 1] ;;
    CALL "quicksort" [V "p" + 1, V "hi"])

def partition : Proc := proc ["lo", "hi"] ["piv", "i", "j", "v", "t"] partitionBody
def quicksort : Proc := proc ["lo", "hi"] ["p"] quicksortBody

/-- The left thread: `quicksort(0, p - 1)`. -/
def left : CCmd := CMD (CALL "quicksort" [0, V "p" - 1])

/-- The right thread: `quicksort(p + 1, n - 1)`. -/
def right : CCmd := CMD (CALL "quicksort" [V "p" + 1, G "n" - 1])

/-- `if 0 < n - 1 then { p := partition(0, n - 1); left ∥ right }`. -/
def main : CCmd :=
  CWHEN (0 <? G "n" - 1) (CMD ("p" ::= CALL "partition" [0, G "n" - 1]) ;;; left ∥ right)

def program : CProgram where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("partition", partition), ("quicksort", quicksort)]
  locals := ["p"]
  main := main

/-- From an array of `n ≥ 0` cells: at the end `a` is sorted and a
    permutation of the entry array. -/
def spec : CSpec where
  pre := Bench.Textbook.QuickSortRec.LenIs "a" "n"
  post := fun σ₀ σ =>
    Bench.Textbook.QuickSortRec.Sorted (σ.arr "a") ∧ (σ.arr "a").Perm (σ₀.arr "a")

end LHL.Conc.Programs.ParallelQuickSort
