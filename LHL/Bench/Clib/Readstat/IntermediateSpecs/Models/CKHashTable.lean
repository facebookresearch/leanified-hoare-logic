-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Readstat.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The open-addressing model

A table of `cap` slots, each a triple `(key_offset, key_length, value)`
stored in three cells, a slot being empty when its `key_length` is 0. An
insertion probes linearly from the slot `h mod cap`, wrapping around, and
takes the first slot that is empty or holds the key. The probe of this table
visits `cap - 1` slots, not `cap`: the slot just before the start is never
looked at (so a table with one free slot, that one, reports full, and a
table of capacity 1 always does).
-/

namespace LHL.Bench.Clib.Readstat.IntermediateSpecs

/-- `key_offset` of slot `i`. -/
def entryOff (cells : List Int) (i : Nat) : Int := cells.getD (3 * i) 0

/-- `key_length` of slot `i`. -/
def entryLen (cells : List Int) (i : Nat) : Int := cells.getD (3 * i + 1) 0

/-- The slot an insertion of the key `(koff, klen)` takes: the first of the
`cap - 1` slots `h mod cap, h mod cap + 1, …` (modulo `cap`) that is empty
or holds the key. -/
def probeSlot (cells : List Int) (cap h koff klen : Int) : Option Nat :=
  ((List.range (cap - 1).toNat).map fun (j : Nat) => ((h % cap + j) % cap).toNat).find?
    fun i => entryLen cells i = 0 || (entryLen cells i = klen && entryOff cells i = koff)

end LHL.Bench.Clib.Readstat.IntermediateSpecs
