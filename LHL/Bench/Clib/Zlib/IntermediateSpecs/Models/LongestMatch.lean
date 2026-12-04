-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.Format
import LHL.Bench.Clib.Zlib.TCB
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.PutByte

/-!
# `longest_match`: definitions

The definitions filed under `LongestMatch` that the contracts mention: its own
contract, and those of later functions that reuse them. `Contracts/LongestMatch.lean`
states the contract itself.
-/

open LHL.Bench.Clib.Zlib.TCB
section
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.LongestMatch
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
def commonPrefixLength (memory : List Int) (left right : Nat) : Nat → Nat
  | 0 => 0
  | remaining + 1 =>
      if BV.norm 8 (memory.getD left 0) = BV.norm 8 (memory.getD right 0) then
        1 + commonPrefixLength memory (left + 1) (right + 1) remaining
      else 0

def searchLoop (statePtr window limit mask nice : Int) :
    Nat → Int → Int → Globals → Int × Globals
  | 0, _, best, state => (best, state)
  | fuel + 1, current, best, state =>
      if limit < current then
        let length := Int.ofNat
          (commonPrefixLength (memory state)
            (window + PutByte.cell state (statePtr + DeflateState.strstart)).toNat
            (window + current).toNat 258)
        if best < length then
          let improved := PutByte.setCell state (statePtr + DeflateState.matchStart) current
          if nice ≤ length then (length, improved)
          else
            let next := BV.norm 16 (PutByte.cell improved
              (PutByte.cell improved (statePtr + DeflateState.prev) +
                BV.binaryTotal 32 .and current mask))
            searchLoop statePtr window limit mask nice fuel next length improved
        else
          let next := BV.norm 16 (PutByte.cell state
            (PutByte.cell state (statePtr + DeflateState.prev) +
              BV.binaryTotal 32 .and current mask))
          searchLoop statePtr window limit mask nice fuel next best state
      else (best, state)

/-- Safety of exactly the hash-chain suffix inspected by `longest_match`.
Comparison ranges are required only while
the outer guard is true, and the next-link cell is required only when the
source actually continues to another node.  The state is threaded because an
improved match updates `match_start` before reading that link. -/
def SearchChainSafe (statePtr window limit mask nice : Int) :
    Nat → Int → Int → Globals → Prop
  | 0, _, _, _ => True
  | fuel + 1, current, best, state =>
      if limit < current then
        RegionValid state
            (window + PutByte.cell state (statePtr + DeflateState.strstart)) 258 ∧
          RegionValid state (window + current) 258 ∧
          let length := Int.ofNat
            (commonPrefixLength (memory state)
              (window + PutByte.cell state
                (statePtr + DeflateState.strstart)).toNat
              (window + current).toNat 258)
          if best < length then
            let improved :=
              PutByte.setCell state (statePtr + DeflateState.matchStart) current
            if nice ≤ length then True
            else
              let index := BV.binaryTotal 32 .and current mask
              let address :=
                PutByte.cell improved (statePtr + DeflateState.prev) + index
              PutByte.ValidRead improved address 1 ∧
                SearchChainSafe statePtr window limit mask nice fuel
                  (BV.norm 16 (PutByte.cell improved address)) length improved
          else
            let index := BV.binaryTotal 32 .and current mask
            let address := PutByte.cell state (statePtr + DeflateState.prev) + index
            PutByte.ValidRead state address 1 ∧
              SearchChainSafe statePtr window limit mask nice fuel
                (BV.norm 16 (PutByte.cell state address)) best state
      else True

def searchResult (state : Globals) (statePtr current : Int) : Int × Globals :=
  let window := PutByte.cell state (statePtr + DeflateState.window)
  let chain0 := BV.norm 32 (PutByte.cell state (statePtr + DeflateState.maxChainLength))
  let best := BV.norm 32 (PutByte.cell state (statePtr + DeflateState.prevLength))
  let nice0 := PutByte.cell state (statePtr + DeflateState.niceMatch)
  let wsize := PutByte.cell state (statePtr + DeflateState.wSize)
  let strstart := PutByte.cell state (statePtr + DeflateState.strstart)
  let limit :=
    if BV.relation 32 .ult (BV.binaryTotal 32 .sub wsize 262) strstart then
      BV.binaryTotal 32 .sub strstart (BV.binaryTotal 32 .sub wsize 262)
    else 0
  let mask := PutByte.cell state (statePtr + DeflateState.wMask)
  let chain :=
    if BV.relation 32 .ule (PutByte.cell state (statePtr + DeflateState.goodMatch))
        (PutByte.cell state (statePtr + DeflateState.prevLength)) then
      BV.binaryTotal 32 .lshr chain0 2
    else chain0
  let nice :=
    if BV.relation 32 .ult (PutByte.cell state (statePtr + DeflateState.lookahead)) nice0
    then PutByte.cell state (statePtr + DeflateState.lookahead) else nice0
  searchLoop statePtr window limit mask nice chain.toNat
    (BV.norm 32 current) best state

def effect (state : Globals) (statePtr current : Int) : Int × Globals :=
  let searched := searchResult state statePtr current
  let lookahead := PutByte.cell searched.2 (statePtr + DeflateState.lookahead)
  (if BV.relation 32 .ule searched.1 lookahead then searched.1 else lookahead,
    searched.2)

def Ready (state : Globals) (statePtr current : Int) : Prop :=
  RegionValid state statePtr DeflateState.size ∧
    let window := PutByte.cell state (statePtr + DeflateState.window)
    let windowSize := PutByte.cell state (statePtr + DeflateState.windowSize)
    let previous := PutByte.cell state (statePtr + DeflateState.prev)
    let wsize := PutByte.cell state (statePtr + DeflateState.wSize)
    let chain0 := BV.norm 32
      (PutByte.cell state (statePtr + DeflateState.maxChainLength))
    let best := BV.norm 32
      (PutByte.cell state (statePtr + DeflateState.prevLength))
    let nice0 := PutByte.cell state (statePtr + DeflateState.niceMatch)
    let strstart := PutByte.cell state (statePtr + DeflateState.strstart)
    let limit :=
      if BV.relation 32 .ult (BV.binaryTotal 32 .sub wsize 262) strstart then
        BV.binaryTotal 32 .sub strstart
          (BV.binaryTotal 32 .sub wsize 262)
      else 0
    let mask := PutByte.cell state (statePtr + DeflateState.wMask)
    let chain :=
      if BV.relation 32 .ule
          (PutByte.cell state (statePtr + DeflateState.goodMatch))
          (PutByte.cell state (statePtr + DeflateState.prevLength)) then
        BV.binaryTotal 32 .lshr chain0 2
      else chain0
    let nice :=
      if BV.relation 32 .ult
          (PutByte.cell state (statePtr + DeflateState.lookahead)) nice0 then
        PutByte.cell state (statePtr + DeflateState.lookahead)
      else nice0
    RegionValid state window windowSize ∧ RegionValid state previous wsize ∧
      0 < wsize ∧ wsize < 4294967296 ∧
      0 ≤ strstart ∧ strstart + 258 ≤ windowSize ∧
      0 ≤ current ∧ current < strstart ∧
      SearchChainSafe statePtr window limit mask nice chain.toNat
        (BV.norm 32 current) best state
end LHL.Bench.Clib.Zlib.IntermediateSpecs.LongestMatch
end
