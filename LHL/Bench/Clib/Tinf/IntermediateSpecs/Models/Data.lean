-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.IntermediateSpecs.Models.Common

/-!
# `struct tinf_data` and `struct tinf_tree` as records

`Hdr` is the first eight cells of `struct tinf_data` (`Code/Layout.lean`): the
bit reader (`source`, `source_end`, `tag`, `bitcount`, `overflow`) and the
writer (`dest_start`, `dest`, `dest_end`). `Huff` is a 305-cell `struct
tinf_tree`. Both hold raw cells, as stored; what the code makes of them
(`BV.cast 16` of a count, the signed `max_sym`) is in the accessors.
`hdrOf`/`treeOf` read a block out of memory, `putHdr`/`putTree` write one
back.
-/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
/-- The eight scalar fields of `struct tinf_data`, in layout order. -/
structure Hdr where
  source : Int
  sourceEnd : Int
  tag : Int
  bitcount : Int
  overflow : Int
  destStart : Int
  dest : Int
  destEnd : Int
  deriving Repr, DecidableEq, BEq

namespace Hdr

def cells (h : Hdr) : List Int :=
  [h.source, h.sourceEnd, h.tag, h.bitcount, h.overflow, h.destStart, h.dest, h.destEnd]

def ofCells (cells : List Int) : Hdr where
  source := cells.getD 0 0
  sourceEnd := cells.getD 1 0
  tag := cells.getD 2 0
  bitcount := cells.getD 3 0
  overflow := cells.getD 4 0
  destStart := cells.getD 5 0
  dest := cells.getD 6 0
  destEnd := cells.getD 7 0

end Hdr

/-- Cells of the header. -/
def hdrCells : Int := 8

/-- The header of the data structure at `d`. -/
def hdrOf (contents : List Int) (d : Int) : Hdr :=
  Hdr.ofCells (slice contents d hdrCells)

/-- Memory with the header at `d` replaced by `h`. -/
def putHdr (contents : List Int) (d : Int) (h : Hdr) : List Int :=
  writeBlock contents d h.cells

/-- A `struct tinf_tree`: `counts[16]`, `symbols[288]`, `max_sym`, raw cells. -/
structure Huff where
  counts : List Int
  symbols : List Int
  maxSym : Int
  deriving Repr, DecidableEq, BEq

namespace Huff

def cells (t : Huff) : List Int := t.counts ++ t.symbols ++ [t.maxSym]

def ofCells (cells : List Int) : Huff where
  counts := cells.take 16
  symbols := (cells.drop 16).take 288
  maxSym := cells.getD 304 0

/-- `t->counts[l]` as the code reads it (`unsigned short`). -/
def count (t : Huff) (l : Nat) : Int := BV.norm 16 (t.counts.getD l 0)

end Huff

/-- The tree at `t`. -/
def treeOf (contents : List Int) (t : Int) : Huff :=
  Huff.ofCells (slice contents t Tree.size)

/-- Memory with the tree at `t` replaced by `tree`. -/
def putTree (contents : List Int) (t : Int) (tree : Huff) : List Int :=
  writeBlock contents t tree.cells

end LHL.Bench.Clib.Tinf.IntermediateSpecs
