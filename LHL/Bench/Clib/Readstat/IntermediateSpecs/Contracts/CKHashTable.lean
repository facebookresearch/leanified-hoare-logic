-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Readstat.Code
import LHL.Bench.Clib.Readstat.IntermediateSpecs.Models.CKHashTable

/-!
# Contract of the hash table insertion
-/

namespace LHL.Bench.Clib.Readstat.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace CkHashInsertNocopy

/-- CKHashTable.c:182-207. `ck_hash_insert_nocopy(key_offset, keylen,
hash_key, value, table)` on a table of `capacity` slots at `entries` (at
most `2^63`, so that `hash_key + capacity - 1` does not wrap), the `off_t`
and `size_t` fields and arguments in their types: when the probe from
`hash_key` (`probeSlot`) finds an empty slot, the key and `value` are stored
there, `count` goes up by one (modulo `2^64`) and the result is 1; when it
finds the key, only that slot's `value` changes, and the result is 1; when
it finds neither, nothing changes and the result is 0. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [koff, klen, h, _value, table] =>
        let cap := cell state table
        let ents := cell state (table + 2)
        RegionValid state table 3 ∧ FitsS 64 koff ∧ FitsU 64 klen ∧ FitsU 64 h ∧
          FitsU 64 cap ∧ cap ≤ 2 ^ 63 ∧ RegionValid state ents (3 * cap) ∧
          Disjoint table 3 ents (3 * cap) ∧
          ∀ i, 0 ≤ i → i < cap →
            FitsS 64 (cell state (ents + 3 * i)) ∧ FitsU 64 (cell state (ents + 3 * i + 1))
    | _ => False
  post := fun args state result final =>
    match args with
    | [koff, klen, h, value, table] =>
        let cap := cell state table
        let ents := cell state (table + 2)
        let cells := region state ents (3 * cap)
        match probeSlot cells cap h koff klen with
        | none => result = 0 ∧ final = state
        | some i =>
            result = 1 ∧
            final = withMemory state
              (if entryLen cells i = 0 then
                writeBlock ((memory state).set (table + 1).toNat ((cell state (table + 1) + 1) % 2 ^ 64))
                  (ents + 3 * i) [koff, klen, value]
              else (memory state).set (ents + 3 * i + 2).toNat value)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end CkHashInsertNocopy

end LHL.Bench.Clib.Readstat.IntermediateSpecs
