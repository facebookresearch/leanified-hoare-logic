-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Pxfwlib.Code
import LHL.Bench.Clib.Pxfwlib.IntermediateSpecs.Models.RingBuf

/-!
# Contracts of the ring buffer write
-/

namespace LHL.Bench.Clib.Pxfwlib.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Hard
namespace RingBufIdxNext

/-- px_ring_buf.c:37-46. `px_ring_buf_idx_next(px_ring_buf, idx)` on a
`uint16_t` `idx`, reading the `uint16_t` field `buf_size`: the next index.
Nothing changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [rb, idx] => RegionValid state (rb + 1) 1 ∧ FitsU 16 (cell state (rb + 1)) ∧ FitsU 16 idx
    | _ => False
  post := fun args state result final =>
    match args with
    | [rb, idx] => result = idxNext (cell state (rb + 1)) idx ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end RingBufIdxNext

namespace RingBufWr

/-- px_ring_buf.c:149-178. `px_ring_buf_wr`
on a ring buffer (`buf_size ≥ 1` cells at `buf`, both indices below
`buf_size`) and a `size_t` count: `k`, the smaller of the count and the
room left, bytes from `data` are stored from the write index on,
cyclically, the write index moves on by `k`, and the result is `k`. The
buffer must not overlap the structure nor the bytes read. Nothing else
changes. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [rb, data, n] =>
        let buf := cell state rb
        let size := cell state (rb + 1)
        let wr := cell state (rb + 2)
        let rd := cell state (rb + 3)
        RegionValid state rb 4 ∧ 1 ≤ size ∧ size < 2 ^ 16 ∧
          0 ≤ wr ∧ wr < size ∧ 0 ≤ rd ∧ rd < size ∧ FitsU 64 n ∧
          RegionValid state buf size ∧ RegionValid state data (min n (ringFree size wr rd)) ∧
          Disjoint rb 4 buf size ∧ Disjoint buf size data (min n (ringFree size wr rd))
    | _ => False
  post := fun args state result final =>
    match args with
    | [rb, data, n] =>
        let buf := cell state rb
        let size := cell state (rb + 1)
        let wr := cell state (rb + 2)
        let rd := cell state (rb + 3)
        let k := min n (ringFree size wr rd)
        result = k ∧
        final = withMemory state
          ((writeBlock (memory state) buf
              (ringWrite (region state buf size) wr (region state data k))).set
            (rb + 2).toNat ((wr + k) % size))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end RingBufWr

end LHL.Bench.Clib.Pxfwlib.IntermediateSpecs
