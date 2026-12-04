-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.IntermediateSpecs.Models.Zlib

/-!
# What the states of the inflater mean

Pure Lean, no program.

* **Frames.** `HdrSane`/`HdrAdvance`/`Advance`: a step of the inflater on the
  data at `d` moves the source pointer forward inside the source, keeps
  `bitcount` in `[0, 32]`, moves `dest` forward inside the destination, and
  below `d` writes only the destination cells between the old and the new
  `dest`. * **The bit reader.** The source is read as the bit stream `vbit src`, the
  bits of its bytes least significant first, followed by zeros (what
  `tinf_refill` shifts in once the source is exhausted, setting `overflow`).
  `ReaderAt srcBase src h pos`: the header `h` has consumed the first `pos`
  bits; it holds the next `bitcount ≤ 7` in `tag`, has read
  `(pos + bitcount) / 8` bytes, and has set `overflow` iff that is more than the
  source has. `BitsAgree src bits`: the bit list `ZlibFormat` reads is a prefix
  of that stream.
* **Trees.** For code lengths `L` (`ZlibFormat`'s lists), `BuildOk L` is the check
  of `tinf_build_tree` (no length over-subscribed; complete, or a single code of
  length 1), `TreeShape L t` says that `t` holds the counts and the sorted
  symbols it builds from `L`, `Decodable t` that the counts of `t` are a
  complete code of at most 288 symbols (what `tinf_decode_symbol` needs not to
  fault), and `tinfDecode` is `tinf_decode_symbol` on a bit stream.
* **An inflate.** `InflateEnv` fixes the data structure, the source, the
  destination, and the memory right after `tinf_uncompress` initialised the
  header. `Tracks e contents pos out`: the reader has consumed `pos` bits and
  the destination holds `out` before `dest`.
-/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
open LHL.Bench.Clib.Zlib
/-! ## Frames -/

/-- A header the reader and writer functions can run on. -/
def HdrSane (h : Hdr) : Prop :=
  0 ≤ h.bitcount ∧ h.bitcount ≤ 32 ∧ h.source ≤ h.sourceEnd ∧
    h.destStart ≤ h.dest ∧ h.dest ≤ h.destEnd

/-! ## The bit reader -/

/-! ## Trees -/

/-- Codes left after length `l`, from the counts of `t`. -/
def kraftLeft (t : Huff) : Nat → Int
  | 0 => 1
  | l + 1 => 2 * kraftLeft t l - t.count (l + 1)

/-- The counts of `t` are a complete prefix code of at most 288 symbols: what
`tinf_decode_symbol` needs to stop by length 15 inside `symbols`. -/
def Decodable (t : Huff) : Prop :=
  (∀ l, l ≤ 15 → 0 ≤ kraftLeft t l) ∧ kraftLeft t 15 = 0 ∧
    ((List.range 15).map fun l => t.count (l + 1)).sum ≤ 288

/-! ## An inflate -/

end LHL.Bench.Clib.Tinf.IntermediateSpecs
