-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Freebsd.Code
import LHL.Bench.Clib.Freebsd.IntermediateSpecs.Models.Common

/-!
# Bit strings

`bitstring(3)`: a bit string is an array of `bitstr_t` words (64-bit), bit
`k` being bit `k % 64` (from the least significant) of word `k / 64`.
`ffs(3)`: the position, numbered from 1, of the least significant set bit,
0 when none is set.
-/

namespace LHL.Bench.Clib.Freebsd.IntermediateSpecs

open LHL LHL.Bench.Clib LHL.Bench.Clib.Hard
/-- The words of the bit string at `bitstr`: the cells from it on. -/
def bitWords (state : Globals) (bitstr : Int) : List Int := (memory state).drop bitstr.toNat

/-- Bit `k` of the bit string with words `words`, each read as its 64-bit
pattern. -/
def bitAt (words : List Int) (k : Nat) : Bool :=
  (BV.norm 64 (words.getD (k / 64) 0)).toNat.testBit (k % 64)

/-- Every bit from `start` to `stop` (inclusive) is `b`. -/
def allBits (words : List Int) (start stop : Nat) (b : Bool) : Bool :=
  (List.range' start (stop + 1 - start)).all (fun k => bitAt words k == b)

/-- The least `p ≥ start` with `p + size ≤ nbits` such that the `size` bits
from `p` are all `b`, or -1. -/
def firstRun (words : List Int) (start nbits size : Nat) (b : Bool) : Int :=
  match (List.range' start (nbits + 1 - (start + size))).find?
      (fun p => allBits words p (p + size - 1) b) with
  | some p => p
  | none => -1

/-- `ffs` of a natural number: the position from 1 of its least significant
set bit, 0 for 0. -/
def ffs (v : Nat) : Nat :=
  if v = 0 then 0 else if v % 2 = 1 then 1 else ffs (v / 2) + 1
termination_by v
decreasing_by omega

end LHL.Bench.Clib.Freebsd.IntermediateSpecs
