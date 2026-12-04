-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Heatshrink.Code
import LHL.Bench.Clib.Heatshrink.TCB

/-!
# Memory vocabulary shared by every heatshrink contract

Cells, blocks written at once, the 64-bit output counter of `output_info`
(`buf[(*output_size)++] = byte`), the arena's room, and agreement below an
address, which is how a contract says that only the arena's scratch cells
changed above the caller's data.
-/

namespace LHL.Bench.Clib.Heatshrink.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Heatshrink.TCB
/-- A memory cell; 0 out of range. -/
def cell (state : Globals) (address : Int) : Int :=
  (memory state).getD address.toNat 0

/-- The state with `mem` replaced, every scalar and every other array kept. -/
def withMemory (state : Globals) (contents : List Int) : Globals :=
  state.putArr "mem" contents

def setCell (state : Globals) (address value : Int) : Globals :=
  withMemory state ((memory state).set address.toNat value)

/-- `cells` written at `base`, the rest of `contents` unchanged. Meant for
blocks that fit (`base + cells.length ≤ contents.length`). -/
def writeBlock (contents : List Int) (base : Int) (cells : List Int) : List Int :=
  contents.take base.toNat ++ cells ++ contents.drop (base.toNat + cells.length)

/-- `buf[(*output_size)++] = value`, with C's 64-bit counter and the byte
store of `uint8_t`: the counter is written first, then the byte, both read
from the current contents, exactly as `decoder_push_byte` and the encoder's
`emit` do it. -/
def emitByte (contents : List Int) (buf outputSize value : Int) : List Int :=
  let position := contents.getD outputSize.toNat 0
  let counted := contents.set outputSize.toNat (BV.binaryTotal 64 .add position 1)
  counted.set (buf + position).toNat (BV.norm 8 value)

/-- `emitByte` for each value in turn. -/
def emitBytes (contents : List Int) (buf outputSize : Int) : List Int → List Int
  | [] => contents
  | value :: rest => emitBytes (emitByte contents buf outputSize value) buf outputSize rest

/-- Two memories of the same length that agree on every cell below `bound`. -/
def AgreeBelow (left right : List Int) (bound : Int) : Prop :=
  left.length = right.length ∧
    ∀ address : Nat, (address : Int) < bound → left.getD address 0 = right.getD address 0

/-- `mem_cap` is the length of `mem`, and the arena (from `heap_top`) has room
for `cells` more cells, as `arena_alloc` checks it. -/
def ArenaRoom (state : Globals) (cells : Int) : Prop :=
  state.vars "mem_cap" = Int.ofNat (memory state).length ∧
    0 ≤ state.vars "heap_top" ∧ state.vars "heap_top" + cells ≤ state.vars "mem_cap"

/-- The `output_info` of a coder call: a buffer of `bufSize` cells and the
counter cell, both valid and apart from each other and from the coder's block
`[coder, coder + coderSize)`. -/
def OutputArea (state : Globals) (coder coderSize buf bufSize outputSize : Int) : Prop :=
  RegionValid state buf bufSize ∧ RegionValid state outputSize 1 ∧ FitsSize bufSize ∧
    PairwiseDisjoint [(coder, coderSize), (buf, bufSize), (outputSize, 1)]

end LHL.Bench.Clib.Heatshrink.IntermediateSpecs
