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
  Textbook benchmark `runLength`: program and specification.

  Generated benchmark module (do not edit).  The task is `Holds spec program`.
  Imports only `LHL.Core` and `LHL.Notation`; well-formedness is checked
  in `RunLengthWf.lean`.
-/
import LHL.Core
import LHL.Notation

namespace LHL.Bench.Textbook.RunLength

/-- Run-length encoding of `a[0..n)` into `val[0..m)` and `len[0..m)`. -/
def mainBody : Cmd :=
  "m" ::= 0 ;;
  "i" ::= 0 ;;
  WHILE (V "i" <? G "n") (
    "val"⟦V "m"⟧ ::= A "a" (V "i") ;;
    "cnt" ::= 0 ;;
    WHILE (V "i" <? G "n" &&? A "a" (V "i") ==? A "val" (V "m")) (
      "cnt" ::= V "cnt" + 1 ;;
      "i" ::= V "i" + 1) ;;
    "len"⟦V "m"⟧ ::= V "cnt" ;;
    "m" ::= V "m" + 1)

def program : Program where
  ints := ["n"]
  arrays := [("a", G "n"), ("val", G "n"), ("len", G "n")]
  procs := [("main", proc [] ["m", "i", "cnt"] mainBody)]
  main := "main"

/-! ## Specification -/

/-- `x` is a faithful length for `a`: non-negative, and equal to `|a|`. Every
array precondition needs this — there is no length primitive, so a program
knows its bound only because it was told, and this is what makes "told
correctly" a hypothesis rather than a hope. -/
def LenIs (a : GAVar) (x : GVar) : Assn :=
  fun σ => 0 ≤ σ.gv x ∧ (σ.arr a).length = (σ.gv x).toNat

/-- `xs[i]`, with `0` outside the range. Only ever used under a bound. -/
abbrev at! (xs : List Int) (i : Nat) : Int := xs.getD i 0

def spec : Spec where
  pre := fun σ => LenIs "a" "n" σ ∧ LenIs "val" "n" σ ∧ LenIs "len" "n" σ
  post := fun σ e =>
    let σ' := e.state
    let m := (σ'.lv "m").toNat
    let vals := (σ'.arr "val").take m
    let lens := (σ'.arr "len").take m
    (vals.zip lens).flatMap (fun vl => List.replicate vl.2.toNat vl.1) = σ.arr "a"
      ∧ (∀ l ∈ lens, 1 ≤ l)
      ∧ (∀ k, k + 1 < m → at! vals k ≠ at! vals (k + 1))
      ∧ σ'.arr "a" = σ.arr "a"

end LHL.Bench.Textbook.RunLength
