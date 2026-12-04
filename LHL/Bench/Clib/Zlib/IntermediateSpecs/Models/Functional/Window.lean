-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Zlib.Code
import LHL.Bench.Clib.Zlib.IntermediateSpecs.Models.Functional.Base

/-!
# Functional models: the compressor's window and dictionary

The window holds the input around the current position: positions
`0 .. strstart - 1` were already tokenized, `strstart .. strstart + lookahead - 1`
are the lookahead. The dictionary is a set of hash chains: `head[h]` is the
most recent position inserted under hash `h`, and `prev[pos & w_mask]` the
position inserted before `pos` under the same hash (`0` is the empty chain,
zlib's `NIL`).

* `hashUpdate`: zlib's rolling hash (`UPDATE_HASH`); after three updates it
  depends on the last three bytes only.
* `chain`: the positions a chain walk visits above a limit.
* `matchLength`: the length of the common prefix of two window positions,
  capped at 258 (`MAX_MATCH`).
* `examined`, `best`: the candidates `longest_match` compares and its result.
* `slid`: an entry after the window slides down by `w_size`.
* `ChainsBelow`: every dictionary entry is empty or a position before a bound.
-/

open LHL.Bench.Clib.Zlib.TCB
namespace LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Window
open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Zlib.TCB
open LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional
/-! ## Fields -/

def window (s : Globals) (p : Int) : Int := field s p DeflateState.window
def wSize (s : Globals) (p : Int) : Int := field s p DeflateState.wSize
def wMask (s : Globals) (p : Int) : Int := field s p DeflateState.wMask
def windowSize (s : Globals) (p : Int) : Int := field s p DeflateState.windowSize
def prevBase (s : Globals) (p : Int) : Int := field s p DeflateState.prev
def headBase (s : Globals) (p : Int) : Int := field s p DeflateState.head
def hashSize (s : Globals) (p : Int) : Int := field s p DeflateState.hashSize
def hashMask (s : Globals) (p : Int) : Int := field s p DeflateState.hashMask
def hashShift (s : Globals) (p : Int) : Int := field s p DeflateState.hashShift
def insH (s : Globals) (p : Int) : Int := field s p DeflateState.insH
def strstart (s : Globals) (p : Int) : Int := field s p DeflateState.strstart
def lookahead (s : Globals) (p : Int) : Int := field s p DeflateState.lookahead
def insert (s : Globals) (p : Int) : Int := field s p DeflateState.insert
def blockStart (s : Globals) (p : Int) : Int := field s p DeflateState.blockStart
def matchStart (s : Globals) (p : Int) : Int := field s p DeflateState.matchStart
def matchLength_ (s : Globals) (p : Int) : Int := field s p DeflateState.matchLength
def prevLength (s : Globals) (p : Int) : Int := field s p DeflateState.prevLength
def highWater (s : Globals) (p : Int) : Int := field s p DeflateState.highWater
def goodMatch (s : Globals) (p : Int) : Int := field s p DeflateState.goodMatch
def niceMatch (s : Globals) (p : Int) : Int := field s p DeflateState.niceMatch
def maxChain (s : Globals) (p : Int) : Int := field s p DeflateState.maxChainLength
def maxLazy (s : Globals) (p : Int) : Int := field s p DeflateState.maxLazyMatch

/-! ## Layout -/

/-- The dictionary's layout: the state block, the window (`2 * w_size`
cells), `prev` (`w_size`) and `head` (`hash_size`) valid and pairwise disjoint;
both sizes powers of two with their masks, the hash shift below 32. -/
structure DictLayout (s : Globals) (p : Int) : Prop where
  block : RegionValid s p DeflateState.size
  windowRegion : RegionValid s (window s p) (windowSize s p)
  prevRegion : RegionValid s (prevBase s p) (wSize s p)
  headRegion : RegionValid s (headBase s p) (hashSize s p)
  disjoint : PairwiseDisjoint
    [(p, DeflateState.size), (window s p, windowSize s p), (prevBase s p, wSize s p),
     (headBase s p, hashSize s p)]
  wSizePow : ∃ bits : Nat, 9 ≤ bits ∧ bits ≤ 15 ∧ wSize s p = 2 ^ bits
  wMask : wMask s p = wSize s p - 1
  windowSize : windowSize s p = 2 * wSize s p
  hashSizePow : ∃ bits : Nat, 8 ≤ bits ∧ bits ≤ 16 ∧ hashSize s p = 2 ^ bits
  hashMask : hashMask s p = hashSize s p - 1
  hashShift : 0 ≤ hashShift s p ∧ hashShift s p < 32

/-! ## Window contents -/

/-- The byte at window position `i`. -/
def byteAt (s : Globals) (p i : Int) : Nat := (cell s (window s p + i) % 256).toNat

/-- The `length` bytes of the window from position `start`. -/
def bytes (s : Globals) (p start length : Int) : List Nat :=
  (region s (window s p + start) length).map fun value => (value % 256).toNat

/-- The window's data: every position before the end of the lookahead. -/
def data (s : Globals) (p : Int) : List Nat := bytes s p 0 (strstart s p + lookahead s p)

/-- The lookahead: the bytes not yet tokenized. -/
def lookaheadBytes (s : Globals) (p : Int) : List Nat :=
  bytes s p (strstart s p) (lookahead s p)

/-! ## The dictionary -/

/-- zlib's rolling hash: shift, mix in one byte, mask (`UPDATE_HASH`). -/
def hashUpdate (shift mask hash byte : Nat) : Nat :=
  (hash <<< shift ^^^ byte) &&& mask

/-- A head entry, as the 16-bit `Pos` it is. -/
def headEntry (s : Globals) (p : Int) (hash : Nat) : Nat :=
  (cell s (headBase s p + hash) % 65536).toNat

/-- A prev entry, as the 16-bit `Pos` it is. -/
def prevEntry (s : Globals) (p : Int) (slot : Nat) : Nat :=
  (cell s (prevBase s p + slot) % 65536).toNat

/-- The position inserted before `pos` under the same hash. -/
def chainNext (s : Globals) (p : Int) (pos : Nat) : Nat :=
  prevEntry s p (pos &&& (wMask s p).toNat)

/-- The positions a walk from `start` visits while they stay above `limit`,
at most `budget` of them. -/
def chain (s : Globals) (p : Int) (limit : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | budget + 1, start =>
      if limit < start then start :: chain s p limit budget (chainNext s p start)
      else []

/-- Every head and prev entry is empty or a position before `bound`. -/
def ChainsBelow (s : Globals) (p : Int) (bound : Int) : Prop :=
  (∀ hash : Nat, hash < (hashSize s p).toNat →
      headEntry s p hash = 0 ∨ (headEntry s p hash : Int) < bound) ∧
    ∀ slot : Nat, slot < (wSize s p).toNat →
      prevEntry s p slot = 0 ∨ (prevEntry s p slot : Int) < bound

/-- An entry once the window has slid down by `wsize`: the same position, now
`wsize` lower, or empty if it slid out. -/
def slid (wsize entry : Nat) : Nat := if wsize ≤ entry then entry - wsize else 0

/-! ## Matches -/

/-- The length of the common prefix of the 258 bytes at `scan` and at
`candidate`. -/
def matchLength (s : Globals) (p : Int) (scan candidate : Nat) : Nat :=
  (((bytes s p scan 258).zip (bytes s p candidate 258)).takeWhile
    fun pair => pair.1 = pair.2).length

/-- The candidates a search compares, in order: it stops after the first one
whose match reaches `nice` and beats `prior`. -/
def examined (length : Nat → Nat) (prior nice : Nat) : List Nat → List Nat
  | [] => []
  | candidate :: rest =>
      if nice ≤ length candidate ∧ prior < length candidate then [candidate]
      else candidate :: examined length prior nice rest

/-- The longest of `prior` and the candidates' match lengths. -/
def best (length : Nat → Nat) (prior : Nat) (candidates : List Nat) : Nat :=
  candidates.foldl (fun acc candidate => max acc (length candidate)) prior

/-- `MAX_DIST`: how far back a match may start. -/
def maxDist (s : Globals) (p : Int) : Int := wSize s p - 262

/-- The search's lower limit: positions at or below it are too far back. -/
def searchLimit (s : Globals) (p : Int) : Nat :=
  if maxDist s p < strstart s p then (strstart s p - maxDist s p).toNat else 0

/-- The chain budget: `max_chain_length`, a quarter of it once the previous
match is already good. -/
def chainBudget (s : Globals) (p : Int) : Nat :=
  if goodMatch s p ≤ prevLength s p then (maxChain s p).toNat / 4
  else (maxChain s p).toNat

/-- The length at which a search stops early: `nice_match`, at most the
lookahead. -/
def niceLength (s : Globals) (p : Int) : Nat :=
  min (niceMatch s p).toNat (lookahead s p).toNat

/-- The candidates `longest_match` compares from `start`. -/
def searched (s : Globals) (p : Int) (start : Nat) : List Nat :=
  examined (matchLength s p (strstart s p).toNat) (prevLength s p).toNat
    (niceLength s p) (chain s p (searchLimit s p) (chainBudget s p) start)

/-- The best length the search finds: at least `prev_length`. -/
def bestLength (s : Globals) (p : Int) (start : Nat) : Nat :=
  best (matchLength s p (strstart s p).toNat) (prevLength s p).toNat (searched s p start)

end LHL.Bench.Clib.Zlib.IntermediateSpecs.Functional.Window
