-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Pxfwlib.Code
import LHL.Bench.Clib.Hard.Memory

/-!
# The ring buffer model

A FIFO ring buffer of `size` cells holds the queue that starts at the read
index `rd` and runs cyclically up to, not including, the write index `wr`:
`(wr - rd) mod size` bytes. One cell is always left free, so that `rd = wr`
means empty: the buffer holds at most `size - 1` bytes. Appending `k` bytes
stores them at the cyclic positions `wr, wr + 1, …` and moves `wr` on by
`k`; the queue becomes the old queue followed by the bytes.
-/

namespace LHL.Bench.Clib.Pxfwlib.IntermediateSpecs

/-- The next index, the `uint16_t` increment wrapping at `2^16`, and at
`size`. -/
def idxNext (size idx : Int) : Int :=
  if size ≤ (idx + 1) % 65536 then 0 else (idx + 1) % 65536

/-- The number of bytes queued. -/
def ringUsed (size wr rd : Int) : Int := (wr - rd) % size

/-- The room left: one cell stays free. -/
def ringFree (size wr rd : Int) : Int := size - 1 - ringUsed size wr rd

/-- The buffer's `size = cells.length` cells after `bytes` (fewer than
`size`) are stored from the write index `wr` on, cyclically: -/
def ringWrite (cells : List Int) (wr : Int) (bytes : List Int) : List Int :=
  (List.range cells.length).map fun (p : Nat) =>
    let j := ((p : Int) - wr) % cells.length
    if j < bytes.length then bytes.getD j.toNat 0 else cells.getD p 0

end LHL.Bench.Clib.Pxfwlib.IntermediateSpecs
