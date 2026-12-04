-- SPDX-License-Identifier: Apache-2.0
-- Generated clib benchmark specification module (do not edit).
import LHL.Bench.Clib.Common
import LHL.Bench.Clib.Tinf.Code
import LHL.Bench.Clib.Tinf.IntermediateSpecs.Contracts.Memory

/-!
# Contracts of the functions of `tinflate.c`

Every contract is exact: the result and the final state are the model's
(`Models/Reader.lean`, `Trees.lean`, `Blocks.lean`), the header of `struct
tinf_data` written back with `putHdr`, trees with `putTree`, output bytes in the
destination cells. `tinf_build_tree` and `tinf_decode_trees`, which use the
arena for stack objects, leave memory as the model says below `heap_top`; above
it, their released stack objects. The relations of their callers
(`DynamicRun`, hence `BlockOfM`, `BlocksRun`, `UncompressRun`) allow those
cells, so the contracts above them are exact again.

The functions on `struct tinf_data` at `d` share one precondition, `DataOk`:
the data structure, the unread source and the destination buffer its header
points to are owned (after the static tables, below `heap_top`) and apart, the
static tables are in place, and `bitcount` is in `[0, 32]`. A tree argument is
one of the two trees inside the data structure. `num` is at most 25, which the
calls respect (at most 13) and which keeps `tinf_refill`'s shifts and its final
assertion within 32 bits.
-/

namespace LHL.Bench.Clib.Tinf.IntermediateSpecs

open LHL LHL.Bench.Clib
open LHL.Bench.Clib.Tinf.TCB
/-- The data structure at `d` is ready for the functions of `tinflate.c`. -/
def DataOk (state : Globals) (d : Int) : Prop :=
  let contents := memory state
  let h := hdrOf contents d
  StaticTables contents ∧ state.vars "mem_cap" = (contents.length : Int) ∧
    Owned state d Data.size ∧ HdrSane h ∧
    Owned state h.source (h.sourceEnd - h.source) ∧
    Owned state h.destStart (h.destEnd - h.destStart) ∧
    PairwiseDisjoint [(d, Data.size), (h.source, h.sourceEnd - h.source),
      (h.destStart, h.destEnd - h.destStart)]

/-- `t` is one of the two trees of the data structure at `d`. -/
def TreeIn (d t : Int) : Prop := t = d + Data.ltree ∨ t = d + Data.dtree

namespace ReadLe16

/-- tinflate.c:60-64. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [p] => Valid (memory state) p 2
    | _ => False
  post := fun args state result final =>
    match args with
    | [p] => result = readLe16M (memory state) p ∧ final = state
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end ReadLe16

namespace Refill

/-- tinflate.c:178-194. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [d, num] => DataOk state d ∧ 0 ≤ num ∧ num ≤ 25
    | _ => False
  post := fun args state final =>
    match args with
    | [d, num] =>
        final = withMemory state
          (putHdr (memory state) d (refillM (memory state) (hdrOf (memory state) d) num))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end Refill

namespace GetbitsNoRefill

/-- tinflate.c:196-210. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [d, num] => DataOk state d ∧ 0 ≤ num ∧ num ≤ (hdrOf (memory state) d).bitcount
    | _ => False
  post := fun args state result final =>
    match args with
    | [d, num] =>
        let r := getbitsNoRefillM (hdrOf (memory state) d) num
        result = r.1 ∧ final = withMemory state (putHdr (memory state) d r.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end GetbitsNoRefill

namespace Getbits

/-- tinflate.c:213-217. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [d, num] => DataOk state d ∧ 0 ≤ num ∧ num ≤ 25
    | _ => False
  post := fun args state result final =>
    match args with
    | [d, num] =>
        let r := getbitsM (memory state) (hdrOf (memory state) d) num
        result = r.1 ∧ final = withMemory state (putHdr (memory state) d r.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Getbits

namespace GetbitsBase

/-- tinflate.c:220-223. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [d, num, _] => DataOk state d ∧ 0 ≤ num ∧ num ≤ 25
    | _ => False
  post := fun args state result final =>
    match args with
    | [d, num, base] =>
        let r := getbitsBaseM (memory state) (hdrOf (memory state) d) num base
        result = r.1 ∧ final = withMemory state (putHdr (memory state) d r.2)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end GetbitsBase

namespace DecodeSymbol

/-- tinflate.c:226-260, on a tree whose counts are a complete code. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [d, t] => DataOk state d ∧ TreeIn d t ∧ Decodable (treeOf (memory state) t)
    | _ => False
  post := fun args state result final =>
    match args with
    | [d, t] =>
        ∃ h : Hdr, decodeSymM (memory state) (hdrOf (memory state) d) (treeOf (memory state) t) =
            some (result, h) ∧
          final = withMemory state (putHdr (memory state) d h)
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecodeSymbol

namespace BuildFixedTrees

/-- tinflate.c:66-107. -/
def spec : VoidSpec where
  pre := fun args state =>
    match args with
    | [lt, dt] =>
        Valid (memory state) lt Tree.size ∧ Valid (memory state) dt Tree.size ∧
          Disjoint lt Tree.size dt Tree.size
    | _ => False
  post := fun args state final =>
    match args with
    | [lt, dt] =>
        final = withMemory state
          (putTree (putTree (memory state) lt fixedLtree) dt (fixedDtree (treeOf (memory state) dt)))
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := VoidSpec.toContract spec
end BuildFixedTrees

namespace BuildTree

/-- tinflate.c:109-174: `num` lengths at most 15 at `lengths`, apart from the
tree, both owned; room in the arena for `offs`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [t, lengths, num] =>
        state.vars "mem_cap" = ((memory state).length : Int) ∧
          Owned state t Tree.size ∧ 0 ≤ num ∧ num ≤ 288 ∧ Owned state lengths num ∧
          Disjoint t Tree.size lengths num ∧
          (∀ i, i < num.toNat → lenAt (slice (memory state) lengths num) i ≤ 15) ∧
          ArenaRoom state offsCells
    | _ => False
  post := fun args state result final =>
    match args with
    | [t, lengths, num] =>
        ∃ (tree : Huff) (contents : List Int),
          buildTreeM (treeOf (memory state) t) (slice (memory state) lengths num) num =
              some (result, tree) ∧
            final = withMemory state contents ∧
            AgreeBelow contents (putTree (memory state) t tree) (state.vars "heap_top")
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end BuildTree

namespace DecodeTrees

/-- tinflate.c:263-385, the trees being those of the data structure. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [d, lt, dt] =>
        DataOk state d ∧ lt = d + Data.ltree ∧ dt = d + Data.dtree ∧
          ArenaRoom state (lengthsCells + offsCells)
    | _ => False
  post := fun args state result final =>
    match args with
    | [d, lt, dt] =>
        ∃ (h : Hdr) (ltree dtree : Huff) (contents : List Int),
          decodeTreesM (memory state) (hdrOf (memory state) d) (treeOf (memory state) lt)
              (treeOf (memory state) dt) = some (result, h, ltree, dtree) ∧
            final = withMemory state contents ∧
            AgreeBelow contents (putTree (putTree (putHdr (memory state) d h) lt ltree) dt dtree)
              (state.vars "heap_top")
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end DecodeTrees

namespace InflateBlockData

/-- tinflate.c:390-480: the literal/length tree a complete code, the distance
tree one too unless empty (`max_sym == -1`, which the code checks before using
it). -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [d, lt, dt] =>
        DataOk state d ∧ lt = d + Data.ltree ∧ dt = d + Data.dtree ∧
          Decodable (treeOf (memory state) lt) ∧
          (BV.relation 32 .eq (BV.norm 32 (treeOf (memory state) dt).maxSym) (BV.norm 32 (-1)) = false →
            Decodable (treeOf (memory state) dt))
    | _ => False
  post := fun args state result final =>
    match args with
    | [d, lt, dt] =>
        ∃ contents : List Int,
          BlockRun (treeOf (memory state) lt) (treeOf (memory state) dt) d (memory state) result
              contents ∧
            final = withMemory state contents
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end InflateBlockData

namespace InflateUncompressedBlock

/-- tinflate.c:483-522. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [d] => DataOk state d
    | _ => False
  post := fun args state result final =>
    match args with
    | [d] =>
        let r := uncompressedM (memory state) d
        result = r.1 ∧ final = withMemory state r.2
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end InflateUncompressedBlock

namespace InflateFixedBlock

/-- tinflate.c:525-532. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [d] => DataOk state d
    | _ => False
  post := fun args state result final =>
    match args with
    | [d] =>
        ∃ contents : List Int, FixedRun d (memory state) result contents ∧
          final = withMemory state contents
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end InflateFixedBlock

namespace InflateDynamicBlock

/-- tinflate.c:535-546. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [d] => DataOk state d ∧ ArenaRoom state (lengthsCells + offsCells)
    | _ => False
  post := fun args state result final =>
    match args with
    | [d] =>
        ∃ contents : List Int, DynamicRun d (memory state) result contents ∧
          final = withMemory state contents
    | _ => False

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end InflateDynamicBlock

/-- The arguments `dest`, `destLen`, `source`, `sourceLen` of
`tinf_uncompress`/`tinf_zlib_uncompress` in memory `contents`, the arena at
`heapTop` with room for the stack objects: the static tables in place, the
source, the destination (as large as `*destLen` says) and the `destLen` cell
owned and apart. -/
def CallRegions (contents : List Int) (heapTop dest destLen source sourceLen : Int) : Prop :=
  let cap := BV.norm 32 (cell contents destLen)
  StaticTables contents ∧ heapTop + stackCells ≤ contents.length ∧
    StaticMemory.firstFree ≤ source ∧ 0 ≤ sourceLen ∧ source + sourceLen ≤ heapTop ∧
    StaticMemory.firstFree ≤ destLen ∧ destLen + 1 ≤ heapTop ∧
    StaticMemory.firstFree ≤ dest ∧ dest + cap ≤ heapTop ∧
    PairwiseDisjoint [(source, sourceLen), (dest, cap), (destLen, 1)]

namespace Uncompress

/-- tinflate.c:557-616: `struct tinf_data d` at `heap_top`. -/
def spec : ReturnSpec where
  pre := fun args state =>
    match args with
    | [dest, destLen, source, sourceLen] =>
        state.vars "mem_cap" = ((memory state).length : Int) ∧
          CallRegions (memory state) (state.vars "heap_top") dest destLen source sourceLen
    | _ => False
  post := fun args state result final =>
    ∃ contents : List Int,
      UncompressRun (state.vars "heap_top") args (memory state) result contents ∧
        final = withMemory state contents

/-- `spec` as a `Contract` of `LHL/Core.lean`. -/
def contract : Contract := ReturnSpec.toContract spec
end Uncompress

end LHL.Bench.Clib.Tinf.IntermediateSpecs
