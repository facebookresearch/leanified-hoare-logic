-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.LongestMatch
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Window

/-!
# `longest_match`: contract

The contract of `LongestMatch`, with the few definitions that mention it.
The definitions it reads are in `Models/`.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LongestMatch
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def exactSpec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, current] => Ready state statePtr current
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, current] =>
        let outcome := effect state statePtr current
        result = outcome.1 ∧ final = outcome.2
    | _ => False

/-- `exactSpec` as a `Contract` of `LHL/Core.lean`. -/
def exactContract : Contract := ReturnSpec.toContract exactSpec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LongestMatch
end

/-! ## The functional contract

`spec` is what the function computes, against the functional models
(`Models/Functional/`); -/

section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LongestMatch
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
/-- `longest_match(s, cur_match)` walks the hash chain from `cur_match`, through
the positions within `MAX_DIST` of `strstart` and at most the chain budget of
them (`searched`), stopping at the first match that reaches `nice_match` and
beats `prev_length`. It returns the best match length (at least
`prev_length`), capped at the lookahead; when a candidate beats
`prev_length`, `match_start` is the first candidate reaching the best length,
else it is unchanged; nothing else changes.

The walk reads no head entry and follows prev entries only, so the pre bounds
the prev entries alone: each is empty or below `strstart`. `deflate_fast` and
`deflate_slow` call it right after `INSERT_STRING(s, s->strstart, hash_head)`,
which puts `strstart` at the head of its chain (so `ChainsBelow` at `strstart`
fails there) and its previous head, below `strstart`, in its prev slot. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [statePtr, current] =>
        Functional.Window.DictLayout state statePtr ∧
          0 ≤ Functional.Window.strstart state statePtr ∧
          Functional.Window.strstart state statePtr + 258 ≤
            Functional.Window.windowSize state statePtr ∧
          0 ≤ current ∧ current < Functional.Window.strstart state statePtr ∧
          (∀ slot : Nat, slot < (Functional.Window.wSize state statePtr).toNat →
            Functional.Window.prevEntry state statePtr slot = 0 ∨
              (Functional.Window.prevEntry state statePtr slot : Int) <
                Functional.Window.strstart state statePtr) ∧
          Functional.UInt32 (Functional.Window.prevLength state statePtr) ∧
          Functional.UInt32 (Functional.Window.goodMatch state statePtr) ∧
          Functional.UInt32 (Functional.Window.niceMatch state statePtr) ∧
          Functional.UInt32 (Functional.Window.maxChain state statePtr) ∧
          Functional.UInt32 (Functional.Window.lookahead state statePtr)
    | _ => False
  post := fun args state result final =>
    match args with
    | [statePtr, current] =>
        let scan := (Functional.Window.strstart state statePtr).toNat
        let best := Functional.Window.bestLength state statePtr current.toNat
        result = min (Int.ofNat best) (Functional.Window.lookahead state statePtr) ∧
          ((Functional.Window.prevLength state statePtr).toNat < best →
            ∃ start, (Functional.Window.searched state statePtr current.toNat).find?
                (fun candidate =>
                  decide (Functional.Window.matchLength state statePtr scan candidate = best)) =
                  some start ∧
              Functional.Window.matchStart final statePtr = start) ∧
          (best = (Functional.Window.prevLength state statePtr).toNat →
            Functional.Window.matchStart final statePtr =
              Functional.Window.matchStart state statePtr) ∧
          Functional.MemOnly state final (Functional.At (statePtr + DeflateState.matchStart))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LongestMatch
end
